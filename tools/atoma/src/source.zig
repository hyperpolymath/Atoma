// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! Experimental source-bound u8 model with one export, one input, one return,
//! and an equality postcondition. The export may call the one function of one
//! imported sibling file. Parsing and lowering remain trusted.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;

const max_nodes = 63;
const max_depth = 16;
const max_tokens = 256;
const NodeIndex = u8;
const ensures = "@ensures";

const Span = struct {
    start: usize,
    end: usize,
};

const Range = struct {
    lower: u8,
    upper: u8,

    fn contains(self: Range, x: u8) bool {
        return x >= self.lower and x < self.upper;
    }

    fn smt(self: Range, w: *std.Io.Writer) std.Io.Writer.Error!void {
        try w.print("(and (bvuge x (_ bv{d} 8)) (bvult x (_ bv{d} 8)))", .{ self.lower, self.upper });
    }

    fn coq(self: Range, w: *std.Io.Writer) std.Io.Writer.Error!void {
        try w.print("andb (Nat.leb {d} x) (Nat.ltb x {d})", .{ self.lower, self.upper });
    }
};

const Expr = union(enum) {
    input,
    literal: u8,
    group: NodeIndex,
    add_wrap: struct { left: NodeIndex, right: NodeIndex },
    /// Call of the imported function, by argument. Only an export has one.
    call: NodeIndex,
    branch: struct { range: Range, then_expr: NodeIndex, else_expr: NodeIndex },
};

const Node = struct {
    expr: Expr,
    span: Span,
    // Each wrapping add requires a u8 operand. An input-free expression can
    // only be an integer literal (possibly grouped), still needing coercion.
    has_input: bool,
};

const Body = struct {
    nodes: [max_nodes]Node = undefined,
    len: u8 = 0,

    fn root(self: *const Body) NodeIndex {
        return self.len - 1;
    }

    fn append(self: *Body, node: Node) NodeIndex {
        const index = self.len;
        self.nodes[index] = node;
        self.len += 1;
        return index;
    }

    pub fn eval(self: *const Body, x: u8) u8 {
        return self.evalNode(null, self.root(), x);
    }

    fn evalNode(self: *const Body, callee: ?*const Body, index: NodeIndex, x: u8) u8 {
        return switch (self.nodes[index].expr) {
            .input => x,
            .literal => |n| n,
            .group => |child| self.evalNode(callee, child, x),
            .add_wrap => |op| self.evalNode(callee, op.left, x) +% self.evalNode(callee, op.right, x),
            .call => |argument| callee.?.eval(self.evalNode(callee, argument, x)),
            .branch => |op| self.evalNode(callee, if (op.range.contains(x)) op.then_expr else op.else_expr, x),
        };
    }

    fn smt(self: *const Body, index: NodeIndex, w: *std.Io.Writer) std.Io.Writer.Error!void {
        switch (self.nodes[index].expr) {
            .input => try w.writeAll("x"),
            .literal => |n| try w.print("(_ bv{d} 8)", .{n}),
            .group => |child| try self.smt(child, w),
            .add_wrap => |op| {
                try w.writeAll("(bvadd ");
                try self.smt(op.left, w);
                try w.writeByte(' ');
                try self.smt(op.right, w);
                try w.writeByte(')');
            },
            .call => |argument| {
                try w.writeAll("(helper ");
                try self.smt(argument, w);
                try w.writeByte(')');
            },
            .branch => |op| {
                try w.writeAll("(ite ");
                try op.range.smt(w);
                try w.writeByte(' ');
                try self.smt(op.then_expr, w);
                try w.writeByte(' ');
                try self.smt(op.else_expr, w);
                try w.writeByte(')');
            },
        }
    }

    fn coq(self: *const Body, index: NodeIndex, w: *std.Io.Writer, operand: bool) std.Io.Writer.Error!void {
        switch (self.nodes[index].expr) {
            .input => try w.writeAll("x"),
            .literal => |n| try w.print("{d}", .{n}),
            .group => |child| {
                try w.writeByte('(');
                try self.coq(child, w, false);
                try w.writeByte(')');
            },
            .add_wrap => |op| {
                if (operand) try w.writeByte('(');
                try w.writeByte('(');
                try self.coq(op.left, w, true);
                try w.writeAll(" + ");
                try self.coq(op.right, w, true);
                try w.writeAll(") mod 256");
                if (operand) try w.writeByte(')');
            },
            .call => |argument| {
                try w.writeAll("(helper ");
                try self.coq(argument, w, true);
                try w.writeByte(')');
            },
            .branch => |op| {
                try w.writeAll("(if ");
                try op.range.coq(w);
                try w.writeAll(" then ");
                try self.coq(op.then_expr, w, false);
                try w.writeAll(" else ");
                try self.coq(op.else_expr, w, false);
                try w.writeByte(')');
            },
        }
    }
};

const Contract = struct {
    add: u8,
    range: ?Range = null,
    span: Span,

    pub fn expected(self: Contract, x: u8) u8 {
        if (self.range) |range| {
            if (!range.contains(x)) return x;
        }
        return x +% self.add;
    }

    fn smt(self: Contract, w: *std.Io.Writer) std.Io.Writer.Error!void {
        if (self.range) |range| {
            try w.writeAll("(ite ");
            try range.smt(w);
            try w.writeByte(' ');
        }
        try w.print("(bvadd x (_ bv{d} 8))", .{self.add});
        if (self.range != null) try w.writeAll(" x)");
    }

    fn coq(self: Contract, w: *std.Io.Writer) std.Io.Writer.Error!void {
        if (self.range) |range| {
            try w.writeAll("(if ");
            try range.coq(w);
            try w.writeAll(" then ");
        }
        try w.print("(x + {d}) mod 256", .{self.add});
        if (self.range != null) try w.writeAll(" else x)");
    }
};

const Helper = struct {
    file: []const u8,
    function: []const u8,
    body: Body,
};

pub const Program = struct {
    body: Body,
    contract: Contract,
    helper: ?Helper = null,
    /// Covers the helper's name and bytes as well when there is one.
    source_hash: [32]u8,

    pub fn eval(self: *const Program, x: u8) u8 {
        return self.body.evalNode(if (self.helper) |*helper| &helper.body else null, self.body.root(), x);
    }

    pub fn counterexample(self: *const Program) ?u8 {
        for (0..256) |i| {
            const x: u8 = @intCast(i);
            if (self.eval(x) != self.contract.expected(x)) return x;
        }
        return null;
    }

    /// The identity printed in every emitted header and in the check report.
    pub fn identity(self: *const Program, w: *std.Io.Writer) !void {
        try w.print("source-blake3:{s}", .{std.fmt.bytesToHex(self.source_hash, .lower)});
        if (self.helper) |helper| try w.print(" helper:{s}", .{helper.file});
    }

    fn coqHelper(self: *const Program, w: *std.Io.Writer) !void {
        if (self.helper) |*helper| {
            try w.writeAll("Definition helper (x : nat) : nat := ");
            try helper.body.coq(helper.body.root(), w, false);
            try w.writeAll(".\n");
        }
    }

    pub fn emit(self: *const Program, w: *std.Io.Writer) !void {
        try w.writeAll("; atoma.source.u8.v1 ");
        try self.identity(w);
        try w.writeAll("\n; Warrant only: frontend and compiler refinement remain trusted\n(set-logic QF_BV)\n");
        if (self.helper) |*helper| {
            try w.writeAll("(define-fun helper ((x (_ BitVec 8))) (_ BitVec 8) ");
            try helper.body.smt(helper.body.root(), w);
            try w.writeAll(")\n");
        }
        try w.writeAll("(declare-fun x () (_ BitVec 8))\n(assert (not (= ");
        try self.body.smt(self.body.root(), w);
        try w.writeByte(' ');
        try self.contract.smt(w);
        try w.writeAll(")))\n(check-sat)\n");
    }

    /// A closed finite-model theorem, not a Zig/compiler refinement proof or
    /// a translation of a solver certificate. A wrong body emits a false
    /// obligation that Coq must reject; no evaluator verdict selects the proof.
    pub fn emitCoq(self: *const Program, w: *std.Io.Writer) !void {
        try w.writeAll("(* atoma.source.u8.coq.v1 ");
        try self.identity(w);
        try w.writeAll(" *)\nFrom Coq Require Import Arith List Bool.\n");
        try self.coqHelper(w);
        try w.writeAll("Definition body (x : nat) : nat := ");
        try self.body.coq(self.body.root(), w, false);
        try w.writeAll(".\nDefinition specification (x : nat) : nat := ");
        try self.contract.coq(w);
        try w.writeAll(".\n");
        try w.writeAll(
            \\Definition domain_check : bool :=
            \\  forallb (fun x => Nat.eqb (body x) (specification x)) (seq 0 256).
            \\Lemma domain_checked : domain_check = true.
            \\Proof. vm_compute. reflexivity. Qed.
            \\Theorem atoma_u8 : forall x : nat, x < 256 -> body x = specification x.
            \\Proof.
            \\  intros x Hx. apply Nat.eqb_eq.
            \\  assert (Hin : In x (seq 0 256)).
            \\  { apply in_seq. split; [apply Nat.le_0_l | exact Hx]. }
            \\  pose proof domain_checked as H.
            \\  unfold domain_check in H. rewrite forallb_forall in H.
            \\  exact (H x Hin).
            \\Qed.
            \\Print Assumptions atoma_u8.
            \\
        );
    }

    /// Restate the expected theorem from source. Referring to body/specification
    /// inside the returned library would only check that library against itself.
    pub fn emitCoqAudit(self: *const Program, w: *std.Io.Writer) !void {
        try w.writeAll("(* atoma.source.u8.audit.v1 ");
        try self.identity(w);
        try w.writeAll(" *)\n");
        if (self.body.nodes[self.body.root()].expr == .branch or self.contract.range != null or self.helper != null) {
            try w.writeAll("From Coq Require Import Arith Bool.\n");
        } else try w.writeAll("From Coq Require Import Arith.\n");
        try w.writeAll("Require Import AtomaProof.\n");
        // After the import, so the statement cannot refer to the library's helper.
        try self.coqHelper(w);
        try w.writeAll("Check (AtomaProof.atoma_u8 : forall x : nat, x < 256 -> ");
        try self.body.coq(self.body.root(), w, false);
        try w.writeAll(" = ");
        try self.contract.coq(w);
        try w.writeAll(").\nPrint Assumptions AtomaProof.atoma_u8.\n");
    }
};

pub const Diagnostic = struct {
    offset: usize = 0,
    reason: []const u8 = "source could not be read by the frontend",
    /// The offset is in the helper file, not in the module that imports it.
    in_helper: bool = false,

    fn record(self: *Diagnostic, offset: usize, reason: []const u8) void {
        self.offset = offset;
        self.reason = reason;
    }

    pub fn location(self: Diagnostic, src: []const u8) struct { line: usize, column: usize } {
        var line: usize = 1;
        var column: usize = 1;
        for (src[0..self.offset]) |byte| {
            if (byte == '\n') {
                line += 1;
                column = 1;
            } else column += 1;
        }
        return .{ .line = line, .column = column };
    }
};

fn tokenSpan(ast: *const Ast, token: Ast.TokenIndex) Span {
    const start: usize = ast.tokenStart(token);
    return .{ .start = start, .end = start + ast.tokenSlice(token).len };
}

const Import = struct {
    alias: []const u8,
    alias_token: Ast.TokenIndex,
    /// Position of the file name inside the quotes.
    file: Span,
};

const Cursor = struct {
    ast: *const Ast,
    diag: *Diagnostic,
    pos: Ast.TokenIndex = 0,
    /// The one callable function. Absent in a single file and inside a helper.
    callee: ?struct { alias: []const u8, function: []const u8 } = null,
    called: bool = false,

    fn text(self: *Cursor) []const u8 {
        return self.ast.tokenSlice(self.pos);
    }

    fn refuse(self: *Cursor, token: Ast.TokenIndex, reason: []const u8) error{UnsupportedSource} {
        self.diag.record(self.ast.tokenStart(token), reason);
        return error.UnsupportedSource;
    }

    fn take(self: *Cursor, want: []const u8) !void {
        return self.expect(want, "expected the closed export or single-return syntax");
    }

    fn expect(self: *Cursor, want: []const u8, reason: []const u8) !void {
        if (!std.mem.eql(u8, self.text(), want)) return self.refuse(self.pos, reason);
        self.pos += 1;
    }

    fn ident(self: *Cursor) ![]const u8 {
        if (self.ast.tokenTag(self.pos) != .identifier) return self.refuse(self.pos, "expected a plain identifier");
        const name = self.text();
        if (name.len == 0 or name[0] == '@' or std.mem.eql(u8, name, "_") or std.zig.isPrimitive(name))
            return self.refuse(self.pos, "quoted, discard, and primitive names are outside the profile");
        self.pos += 1;
        return name;
    }

    /// `const <alias> = @import("<name>.zig");` with a bare sibling file name.
    fn importDecl(self: *Cursor) !Import {
        const form = "expected an import of the form const <name> = @import(\"<file>.zig\");";
        try self.expect("const", form);
        const alias_token = self.pos;
        const alias = try self.ident();
        for ([_][]const u8{ "=", "@import", "(" }) |want| try self.expect(want, form);
        if (self.ast.tokenTag(self.pos) != .string_literal) return self.refuse(self.pos, form);
        const quoted = tokenSpan(self.ast, self.pos);
        const file = self.text()[1 .. self.text().len - 1];
        if (std.mem.indexOfAny(u8, file, "/\\") != null)
            return self.refuse(self.pos, "an import must name a sibling file, without a path or an escape");
        if (!std.mem.endsWith(u8, file, ".zig"))
            return self.refuse(self.pos, "package imports are outside the profile; expected a sibling .zig file");
        const stem = file[0 .. file.len - ".zig".len];
        for (stem) |byte| {
            if (!std.ascii.isAlphabetic(byte) and byte != '_') return self.refuse(self.pos, file_name_reason);
        }
        if (stem.len == 0) return self.refuse(self.pos, file_name_reason);
        self.pos += 1;
        for ([_][]const u8{ ")", ";" }) |want| try self.expect(want, form);
        if (self.ast.tokenTag(self.pos) == .keyword_const) return self.refuse(self.pos, "expected exactly one import and no other declaration");
        return .{ .alias = alias, .alias_token = alias_token, .file = .{ .start = quoted.start + 1, .end = quoted.end - 1 } };
    }

    /// The part a helper shares with an export: a u8 result and one return
    /// expression, in the only declaration after `before` others.
    fn closedBody(self: *Cursor, fn_token: Ast.TokenIndex, before: usize, input: []const u8) !Body {
        const ast = self.ast;
        try self.take("u8");
        const block_token = self.pos;
        try self.take("{");
        const return_token = self.pos;
        try self.take("return");

        const decls = ast.rootDecls();
        if (decls.len <= before or ast.nodeTag(decls[before]) != .fn_decl or ast.nodeMainToken(decls[before]) != fn_token)
            return self.refuse(fn_token, "expected a top-level function definition");
        if (decls.len != before + 1) return self.refuse(ast.firstToken(decls[before + 1]), "expected exactly one top-level declaration");
        const block = ast.nodeData(decls[before]).node_and_node[1];
        var statement_buffer: [2]Ast.Node.Index = undefined;
        const statements = ast.blockStatements(&statement_buffer, block) orelse return self.refuse(block_token, "expected a plain function block");
        if (ast.nodeMainToken(block) != block_token or statements.len == 0 or ast.nodeTag(statements[0]) != .@"return" or ast.nodeMainToken(statements[0]) != return_token)
            return self.refuse(return_token, "expected one return statement");
        if (statements.len != 1) return self.refuse(ast.nodeMainToken(statements[1]), "expected one return statement");
        const expr = ast.nodeData(statements[0]).opt_node.unwrap() orelse return self.refuse(return_token, "expected a return value");
        if (ast.firstToken(expr) != self.pos) return self.refuse(self.pos, "expected the return expression");
        var body: Body = .{};
        _ = try self.lowerReturn(&body, input, expr);
        self.pos = ast.lastToken(expr) + 1;
        try self.take(";");
        try self.take("}");
        if (ast.tokenTag(self.pos) != .eof) return self.refuse(self.pos, "expected the end of the closed module");
        return body;
    }

    fn lowerReturn(self: *Cursor, body: *Body, input: []const u8, node: Ast.Node.Index) error{UnsupportedSource}!NodeIndex {
        const ast = self.ast;
        const branch = ast.fullIf(node) orelse return self.lowerExpr(body, input, node, 1);
        if (branch.payload_token) |token| return self.refuse(token - 1, "captures are outside the range branch profile");
        if (branch.error_token) |token| return self.refuse(token - 1, "captures are outside the range branch profile");
        const else_node = branch.ast.else_expr.unwrap() orelse
            return self.refuse(ast.lastToken(branch.ast.then_expr) + 1, "the range branch requires an else expression");

        const condition = branch.ast.cond_expr;
        if (ast.nodeTag(condition) != .bool_and)
            return self.refuse(ast.nodeMainToken(condition), "expected a guard of the form <parameter> >= <lower> and <parameter> < <upper>");
        const lower_cmp, const upper_cmp = ast.nodeData(condition).node_and_node;
        const lower_bound = try self.lowerBound(input, lower_cmp, .greater_or_equal, "expected >= for the lower bound");
        const upper_bound = try self.lowerBound(input, upper_cmp, .less_than, "expected < for the upper bound");
        if (lower_bound >= upper_bound) {
            const upper_literal = ast.nodeData(upper_cmp).node_and_node[1];
            return self.refuse(ast.nodeMainToken(upper_literal), "the range must have a strictly smaller lower bound");
        }

        const then_expr = try self.lowerExpr(body, input, branch.ast.then_expr, 2);
        const else_expr = try self.lowerExpr(body, input, else_node, 2);
        if (!body.nodes[then_expr].has_input)
            return self.refuse(ast.firstToken(branch.ast.then_expr), "the then expression must use the declared u8 parameter");
        if (!body.nodes[else_expr].has_input)
            return self.refuse(ast.firstToken(else_node), "the else expression must use the declared u8 parameter");

        const token = branch.ast.if_token;
        if (body.len == max_nodes) return self.refuse(token, "expression exceeds 63 nodes");
        return body.append(.{
            .expr = .{ .branch = .{
                .range = .{ .lower = lower_bound, .upper = upper_bound },
                .then_expr = then_expr,
                .else_expr = else_expr,
            } },
            .span = .{ .start = tokenSpan(ast, token).start, .end = body.nodes[else_expr].span.end },
            .has_input = true,
        });
    }

    fn lowerBound(self: *Cursor, input: []const u8, node: Ast.Node.Index, comparison: Ast.Node.Tag, reason: []const u8) error{UnsupportedSource}!u8 {
        const ast = self.ast;
        if (ast.nodeTag(node) != comparison) return self.refuse(ast.nodeMainToken(node), reason);
        const input_node, const bound_node = ast.nodeData(node).node_and_node;
        const input_token = ast.nodeMainToken(input_node);
        if (ast.nodeTag(input_node) != .identifier or !std.mem.eql(u8, ast.tokenSlice(input_token), input))
            return self.refuse(input_token, "expected the declared u8 parameter in the guard");
        const bound_token = ast.nodeMainToken(bound_node);
        if (ast.nodeTag(bound_node) != .number_literal) return self.refuse(bound_token, canonical_byte_reason);
        return parseDecimalByte(ast.tokenSlice(bound_token)) orelse return self.refuse(bound_token, canonical_byte_reason);
    }

    fn lowerExpr(self: *Cursor, body: *Body, input: []const u8, node: Ast.Node.Index, depth: usize) error{UnsupportedSource}!NodeIndex {
        const ast = self.ast;
        const token = ast.nodeMainToken(node);
        if (depth > max_depth) return self.refuse(token, "expression depth exceeds 16");
        var lowered: Node = .{ .expr = undefined, .span = tokenSpan(ast, token), .has_input = false };
        switch (ast.nodeTag(node)) {
            .identifier => {
                if (!std.mem.eql(u8, ast.tokenSlice(token), input)) return self.refuse(token, "expected the declared u8 parameter");
                lowered.expr = .input;
                lowered.has_input = true;
            },
            .number_literal => {
                const n = switch (std.zig.parseNumberLiteral(ast.tokenSlice(token))) {
                    .int => |value| std.math.cast(u8, value) orelse return self.refuse(token, "expected an integer literal in 0..255"),
                    else => return self.refuse(token, "expected an integer literal in 0..255"),
                };
                lowered.expr = .{ .literal = n };
            },
            .grouped_expression => {
                const child_node, const close_token = ast.nodeData(node).node_and_token;
                const child = try self.lowerExpr(body, input, child_node, depth + 1);
                lowered.expr = .{ .group = child };
                lowered.span.end = tokenSpan(ast, close_token).end;
                lowered.has_input = body.nodes[child].has_input;
            },
            .add_wrap => {
                const left_node, const right_node = ast.nodeData(node).node_and_node;
                const left = try self.lowerExpr(body, input, left_node, depth + 1);
                const right = try self.lowerExpr(body, input, right_node, depth + 1);
                if (!body.nodes[left].has_input and !body.nodes[right].has_input)
                    return self.refuse(token, "wrapping addition requires an operand typed by the u8 parameter");
                lowered.expr = .{ .add_wrap = .{ .left = left, .right = right } };
                lowered.span = .{ .start = body.nodes[left].span.start, .end = body.nodes[right].span.end };
                lowered.has_input = true;
            },
            .call_one, .call_one_comma, .call, .call_comma => {
                if (self.callee == null) return self.refuse(token, unsupported_expression);
                lowered.expr = .{ .call = try self.lowerArgument(body, input, node, depth) };
                lowered.span = .{ .start = tokenSpan(ast, ast.firstToken(node)).start, .end = tokenSpan(ast, ast.lastToken(node)).end };
                lowered.has_input = true;
            },
            else => return self.refuse(token, unsupported_expression),
        }
        if (body.len == max_nodes) return self.refuse(token, "expression exceeds 63 nodes");
        return body.append(lowered);
    }

    /// Admit `<alias>.<function>(<parameter>)` once, and return its argument.
    fn lowerArgument(self: *Cursor, body: *Body, input: []const u8, node: Ast.Node.Index, depth: usize) error{UnsupportedSource}!NodeIndex {
        const ast = self.ast;
        const callee = self.callee.?;
        const first = ast.firstToken(node);
        const open = ast.nodeMainToken(node);
        var buffer: [1]Ast.Node.Index = undefined;
        const call = ast.fullCall(&buffer, node).?.ast;
        if (ast.nodeTag(call.fn_expr) != .field_access or open != first + 3 or !std.mem.eql(u8, ast.tokenSlice(first), callee.alias))
            return self.refuse(first, "only the imported function may be called; recursion and other callees are refused");
        if (!std.mem.eql(u8, ast.tokenSlice(open - 1), callee.function))
            return self.refuse(open - 1, "the imported file does not declare this function");
        if (ast.nodeTag(node) != .call_one or call.params.len != 1)
            return self.refuse(open, "the imported function takes exactly one argument");
        if (ast.nodeTag(call.params[0]) != .identifier)
            return self.refuse(ast.firstToken(call.params[0]), "the argument must be the declared u8 parameter");
        if (self.called) return self.refuse(first, "expected exactly one call of the imported function");
        self.called = true;
        return self.lowerExpr(body, input, call.params[0], depth + 1);
    }
};

fn parse(alloc: Allocator, srcz: [:0]const u8, diag: *Diagnostic) !Ast {
    if (std.mem.indexOfScalar(u8, srcz, 0)) |offset| {
        diag.record(offset, "embedded NUL byte");
        return error.ParseError;
    }
    // Bound work in the pinned Zig parser before it sees nested syntax.
    var tokenizer = std.zig.Tokenizer.init(srcz);
    for (0..max_tokens + 1) |count| {
        const token = tokenizer.next();
        if (token.tag == .eof) break;
        if (count == max_tokens) {
            diag.record(token.loc.start, "source exceeds 256 tokens");
            return error.UnsupportedSource;
        }
    }
    var ast = try Ast.parse(alloc, srcz, .zig);
    errdefer ast.deinit(alloc);
    if (ast.errors.len != 0) {
        diag.record(ast.tokenStart(ast.errors[0].token), "invalid Zig syntax");
        return error.ParseError;
    }
    return ast;
}

pub const HelperFile = struct { name: []const u8, src: []const u8 };

/// The sibling file that `src` imports, or null for a single-file module.
/// The diagnostic is left at the name, for a caller that cannot read the file.
pub fn importName(alloc: Allocator, src: []const u8, diag: *Diagnostic) !?[]const u8 {
    diag.* = .{};
    const srcz = try alloc.dupeZ(u8, src);
    defer alloc.free(srcz);
    var ast = try parse(alloc, srcz, diag);
    defer ast.deinit(alloc);
    if (ast.tokenTag(0) != .keyword_const) return null;
    var c = Cursor{ .ast = &ast, .diag = diag };
    const import = try c.importDecl();
    diag.offset = import.file.start;
    return src[import.file.start..import.file.end];
}

/// `pub fn <name>(<parameter>: u8) u8 { return <expression>; }` and nothing else.
fn lowerHelper(alloc: Allocator, file: HelperFile, diag: *Diagnostic) !Helper {
    const srcz = try alloc.dupeZ(u8, file.src);
    defer alloc.free(srcz);
    var ast = try parse(alloc, srcz, diag);
    defer ast.deinit(alloc);
    var c = Cursor{ .ast = &ast, .diag = diag };
    switch (ast.tokenTag(0)) {
        .keyword_const => return c.refuse(0, "a helper may not import a file or declare a constant"),
        .keyword_fn => return c.refuse(0, "the imported function must be declared pub"),
        else => {},
    }
    const form = "expected a helper of the form pub fn <name>(<parameter>: u8) u8";
    try c.expect("pub", form);
    const fn_token = c.pos;
    try c.expect("fn", form);
    const name = tokenSpan(&ast, c.pos);
    const function = try c.ident();
    try c.expect("(", form);
    const input_token = c.pos;
    const input = try c.ident();
    if (std.mem.eql(u8, input, function)) return c.refuse(input_token, "parameter shadows the helper name");
    for ([_][]const u8{ ":", "u8", ")" }) |want| try c.expect(want, form);
    const body = try c.closedBody(fn_token, 0, input);
    // Zig refuses an unused parameter, so this file could not be compiled.
    if (!body.nodes[body.root()].has_input) return c.refuse(input_token, "the helper must use its parameter");
    return .{ .file = file.name, .function = file.src[name.start..name.end], .body = body };
}

pub fn lower(alloc: Allocator, src: []const u8, diagnostic: ?*Diagnostic) !Program {
    return lowerModule(alloc, src, null, diagnostic);
}

/// Lower `src` with the file it imports, as found by `importName`. The result
/// refers to the helper's name.
pub fn lowerModule(alloc: Allocator, src: []const u8, helper_file: ?HelperFile, diagnostic: ?*Diagnostic) !Program {
    var local_diag: Diagnostic = .{};
    const diag = diagnostic orelse &local_diag;
    diag.* = .{ .in_helper = helper_file != null };
    const helper: ?Helper = if (helper_file) |file| try lowerHelper(alloc, file, diag) else null;
    diag.* = .{};
    const srcz = try alloc.dupeZ(u8, src);
    defer alloc.free(srcz);
    var ast = try parse(alloc, srcz, diag);
    defer ast.deinit(alloc);
    var c = Cursor{ .ast = &ast, .diag = diag };
    const import: ?Import = if (helper) |h| found: {
        const import = try c.importDecl();
        if (!std.mem.eql(u8, src[import.file.start..import.file.end], h.file)) {
            diag.record(import.file.start, "the supplied helper is not the imported file");
            return error.UnsupportedSource;
        }
        c.callee = .{ .alias = import.alias, .function = h.function };
        break :found import;
    } else null;
    var post_token: ?Ast.TokenIndex = null;
    while (ast.tokenTag(c.pos) == .doc_comment) : (c.pos += 1) {
        const comment = std.mem.trim(u8, c.text()[3..], " \t\r");
        if (std.mem.startsWith(u8, comment, ensures) and comment.len > ensures.len and
            (comment[ensures.len] == ' ' or comment[ensures.len] == '\t'))
        {
            if (post_token != null) {
                diag.record(ast.tokenStart(c.pos), "duplicate @ensures clause");
                return error.UnsupportedContract;
            }
            post_token = c.pos;
        } else if (std.mem.indexOfScalar(u8, comment, '@') != null) {
            diag.record(ast.tokenStart(c.pos), "unsupported contract annotation");
            return error.UnsupportedContract;
        }
    }
    const annotation = post_token orelse {
        diag.record(ast.tokenStart(c.pos), "expected an @ensures clause on the export");
        return error.MissingContract;
    };

    // Constrain the declaration independently from lowering the return value.
    try c.take("export");
    const fn_token = c.pos;
    try c.take("fn");
    const function_name = try c.ident();
    try c.take("(");
    const input_token = c.pos;
    const input = try c.ident();
    if (std.mem.eql(u8, input, function_name)) return c.refuse(input_token, "parameter shadows the export name");
    if (import) |i| {
        if (std.mem.eql(u8, i.alias, function_name) or std.mem.eql(u8, i.alias, input))
            return c.refuse(i.alias_token, "the import name is declared twice");
    }
    try c.take(":");
    try c.take("u8");
    try c.take(")");
    try c.take("callconv");
    try c.take("(");
    try c.take(".");
    try c.take("c");
    try c.take(")");
    const body = try c.closedBody(fn_token, if (import == null) 0 else 1, input);
    if (import) |i| {
        if (!c.called) return c.refuse(i.alias_token, "the imported function is never called");
    }

    const contract_span = tokenSpan(&ast, annotation);
    const formula = std.mem.trimStart(u8, ast.tokenSlice(annotation)[3..], " \t\r")[ensures.len..];
    const contract = try parseContract(formula, input, contract_span, diag);
    var hash: [32]u8 = undefined;
    var hasher = std.crypto.hash.Blake3.init(.{});
    if (helper_file) |file| {
        // The lengths keep the boundary between the two files unambiguous.
        var lengths: [64]u8 = undefined;
        hasher.update("atoma.source.u8.import.v1\n");
        hasher.update(file.name);
        hasher.update(std.fmt.bufPrint(&lengths, "\n{d} {d}\n", .{ src.len, file.src.len }) catch unreachable);
        hasher.update(src);
        hasher.update(file.src);
    } else {
        hasher.update("atoma.source.u8.v1\n");
        hasher.update(src);
    }
    hasher.final(&hash);
    return .{ .body = body, .contract = contract, .helper = helper, .source_hash = hash };
}

const file_name_reason = "an import name must be letters and underscores followed by .zig";
const unsupported_expression = "unsupported return expression; expected parameter, u8 literal, grouping, or +%";

const canonical_byte_reason = "expected a canonical decimal byte literal in 0..255";

fn parseDecimalByte(word: []const u8) ?u8 {
    if (word.len == 0 or (word.len > 1 and word[0] == '0')) return null;
    for (word) |byte| {
        if (!std.ascii.isDigit(byte)) return null;
    }
    return std.fmt.parseInt(u8, word, 10) catch null;
}

const ContractCursor = struct {
    words: std.mem.TokenIterator(u8, .any),
    start: usize,
    diag: *Diagnostic,

    fn next(self: *ContractCursor) []const u8 {
        return self.words.next() orelse "";
    }

    fn refuse(self: *ContractCursor, word: []const u8, reason: []const u8) error{UnsupportedContract} {
        self.diag.record(self.start + self.words.index - word.len, reason);
        return error.UnsupportedContract;
    }

    fn take(self: *ContractCursor, expected: []const []const u8) error{UnsupportedContract}!void {
        for (expected) |want| {
            const word = self.next();
            if (!std.mem.eql(u8, word, want)) return self.refuse(word, "unexpected token in the @ensures clause");
        }
    }

    fn decimalByte(self: *ContractCursor) error{UnsupportedContract}!u8 {
        const word = self.next();
        return parseDecimalByte(word) orelse return self.refuse(word, canonical_byte_reason);
    }
};

fn parseContract(formula: []const u8, input: []const u8, span: Span, diag: *Diagnostic) error{UnsupportedContract}!Contract {
    var c: ContractCursor = .{ .words = std.mem.tokenizeAny(u8, formula, " \t\r"), .start = span.end - formula.len, .diag = diag };
    try c.take(&.{ "result", "==" });
    var contract: Contract = .{ .add = undefined, .span = span };
    const form = c.next();
    if (std.mem.eql(u8, form, "if")) {
        const lower_bound = try c.decimalByte();
        try c.take(&.{ "<=", input, "<" });
        const upper_word = c.next();
        const upper_bound = parseDecimalByte(upper_word) orelse return c.refuse(upper_word, canonical_byte_reason);
        if (lower_bound >= upper_bound) return c.refuse(upper_word, "the range must have a strictly smaller lower bound");
        contract.range = .{ .lower = lower_bound, .upper = upper_bound };
        try c.take(&.{ "then", input, "+%" });
        contract.add = try c.decimalByte();
        try c.take(&.{ "else", input });
    } else {
        if (!std.mem.eql(u8, form, input)) return c.refuse(form, "expected the declared u8 parameter or if in the @ensures clause");
        try c.take(&.{"+%"});
        const word = c.next();
        contract.add = std.fmt.parseInt(u8, word, 0) catch return c.refuse(word, "expected an integer literal in 0..255");
    }
    if (c.words.next()) |word| return c.refuse(word, "unexpected trailing token in the @ensures clause");
    return contract;
}

const good =
    \\/// @ensures result == x +% 1
    \\export fn increment(x: u8) callconv(.c) u8 { return x +% 1; }
;

test "source-derived u8 obligation includes overflow edge and source identity" {
    const p = try lower(std.testing.allocator, good, null);
    try std.testing.expectEqual(@as(?u8, null), p.counterexample());
    try std.testing.expectEqual(@as(u8, 0), p.body.eval(255));
    const q = try lower(std.testing.allocator, good ++ "\n// changed source\n", null);
    try std.testing.expect(!std.mem.eql(u8, &p.source_hash, &q.source_hash));
    var out = std.Io.Writer.Allocating.init(std.testing.allocator);
    defer out.deinit();
    try p.emit(&out.writer);
    try std.testing.expect(std.mem.indexOf(u8, out.written(), "(bvadd x (_ bv1 8))") != null);
}

test "wrong body with unchanged contract has a counterexample" {
    const bad =
        \\/// @ensures result == x +% 1
        \\export fn increment(x: u8) callconv(.c) u8 { return x +% 2; }
    ;
    const p = try lower(std.testing.allocator, bad, null);
    try std.testing.expectEqual(@as(?u8, 0), p.counterexample());
}

test "closed pilot rejects calls imports branching ordinary addition and contracts it cannot interpret" {
    const prefix = "/// @ensures result == x +% 1\nexport fn increment(x: u8) callconv(.c) u8 { ";
    for ([_][]const u8{
        prefix ++ "return increment(x); }",
        prefix ++ "return x + 1; }",
        prefix ++ "if (x == 0) return 1; return x; }",
        prefix ++ "return x +% 256; }",
        good ++ "\nconst other = @import(\"other.zig\");",
    }) |src| try std.testing.expectError(error.UnsupportedSource, lower(std.testing.allocator, src, null));
    try std.testing.expectError(error.MissingContract, lower(std.testing.allocator, "const hidden = @import(\"other.zig\");\n" ++ good, null));
    try std.testing.expectError(error.UnsupportedContract, lower(std.testing.allocator, "/// @requires true\n" ++ good, null));
    try std.testing.expectError(error.UnsupportedContract, lower(std.testing.allocator, "/// @ensures result == x +% 1\n" ++ good, null));
    try std.testing.expectError(error.UnsupportedSource, lower(std.testing.allocator, "/// @ensures result == _ +% 1\nexport fn f(_: u8) callconv(.c) u8 { return _; }", null));
    try std.testing.expectError(error.UnsupportedSource, lower(std.testing.allocator, "/// @ensures result == x +% 1\nexport fn bool(x: u8) callconv(.c) u8 { return x; }", null));
}

test "grouped operands retain their source span and take their type from either side" {
    const src = "/// @ensures result == value +% 0\nexport fn identity(value: u8) callconv(.c) u8 { return (1) +% (value +% 0xff); }";
    const p = try lower(std.testing.allocator, src, null);
    try std.testing.expectEqual(@as(?u8, null), p.counterexample());
    const span = p.body.nodes[p.body.root()].span;
    try std.testing.expectEqualStrings("(1) +% (value +% 0xff)", src[span.start..span.end]);
    try std.testing.expectEqualStrings("/// @ensures result == value +% 0", src[p.contract.span.start..p.contract.span.end]);
}

test "nested unsupported operations report the offending token" {
    const prefix = "/// @ensures result == x +% 1\nexport fn increment(x: u8) callconv(.c) u8 { return ";
    for ([_][]const u8{ "x +% (2 + 3)", "x +% (2 +% 3)", "x +% 0x_1" }, [_][]const u8{ "+", "+%", "0x_1" }) |expr, token| {
        var diagnostic: Diagnostic = .{};
        const src = try std.fmt.allocPrint(std.testing.allocator, "{s}{s}; }}", .{ prefix, expr });
        defer std.testing.allocator.free(src);
        try std.testing.expectError(error.UnsupportedSource, lower(std.testing.allocator, src, &diagnostic));
        try std.testing.expectEqualStrings(token, src[diagnostic.offset..][0..token.len]);
        try std.testing.expectEqual(@as(usize, 2), diagnostic.location(src).line);
    }
    const deep = prefix ++ ("(" ** 16) ++ "x" ++ (")" ** 16) ++ "; }";
    try std.testing.expectError(error.UnsupportedSource, lower(std.testing.allocator, deep, null));
}

const ascii_contract = "/// @ensures result == if 65 <= byte < 91 then byte +% 32 else byte\n";
const ascii_function = "export fn lowercase(byte: u8) callconv(.c) u8 { return ";
const ascii_body = "if (byte >= 65 and byte < 91) byte +% 32 else byte";
const ascii_source = ascii_contract ++ ascii_function ++ ascii_body ++ "; }";

test "half-open ASCII range has matching closed obligations and exact byte boundaries" {
    const p = try lower(std.testing.allocator, ascii_source, null);
    try std.testing.expectEqual(@as(?u8, null), p.counterexample());
    for ([_]u8{ 0, 64, 65, 90, 91, 255 }, [_]u8{ 0, 64, 97, 122, 91, 255 }) |input, expected| {
        try std.testing.expectEqual(expected, p.body.eval(input));
        try std.testing.expectEqual(expected, p.contract.expected(input));
    }
    const span = p.body.nodes[p.body.root()].span;
    try std.testing.expectEqualStrings(ascii_body, ascii_source[span.start..span.end]);

    const smt_expr = "(ite (and (bvuge x (_ bv65 8)) (bvult x (_ bv91 8))) (bvadd x (_ bv32 8)) x)";
    const coq_expr = "(if andb (Nat.leb 65 x) (Nat.ltb x 91) then (x + 32) mod 256 else x)";
    var out = std.Io.Writer.Allocating.init(std.testing.allocator);
    defer out.deinit();
    try p.emit(&out.writer);
    try std.testing.expect(std.mem.endsWith(u8, out.written(), "(assert (not (= " ++ smt_expr ++ " " ++ smt_expr ++ ")))\n(check-sat)\n"));
    out.clearRetainingCapacity();
    try p.emitCoq(&out.writer);
    try std.testing.expect(std.mem.indexOf(u8, out.written(), "Definition body (x : nat) : nat := " ++ coq_expr ++ ".\nDefinition specification (x : nat) : nat := " ++ coq_expr ++ ".\n") != null);
    out.clearRetainingCapacity();
    try p.emitCoqAudit(&out.writer);
    try std.testing.expect(std.mem.indexOf(u8, out.written(), "Check (AtomaProof.atoma_u8 : forall x : nat, x < 256 -> " ++ coq_expr ++ " = " ++ coq_expr ++ ").\n") != null);
}

test "range body and contract independently determine counterexamples" {
    const body_off_by_one = ascii_contract ++ ascii_function ++ "if (byte >= 65 and byte < 92) byte +% 32 else byte; }";
    const wrong_increment = "/// @ensures result == if 65 <= byte < 91 then byte +% 31 else byte\n" ++ ascii_function ++ ascii_body ++ "; }";
    const wrong_contract_range = "/// @ensures result == if 65 <= byte < 90 then byte +% 32 else byte\n" ++ ascii_function ++ ascii_body ++ "; }";
    const straight_body = ascii_contract ++ ascii_function ++ "byte; }";
    const straight_contract = "/// @ensures result == byte +% 0\n" ++ ascii_function ++ ascii_body ++ "; }";
    for ([_][]const u8{ body_off_by_one, wrong_increment, wrong_contract_range, straight_body, straight_contract }, [_]u8{ 91, 65, 90, 65, 65 }) |src, input| {
        const p = try lower(std.testing.allocator, src, null);
        try std.testing.expectEqual(@as(?u8, input), p.counterexample());
    }
}

test "range branches retain group and wrapping addition semantics above signed byte range" {
    const src =
        \\/// @ensures result == if 0 <= x < 255 then x +% 255 else x
        \\export fn adjust(x: u8) callconv(.c) u8 {
        \\    return if (x >= 0 and x < 255) (0xff) +% (x +% 0) else (x);
        \\}
    ;
    const p = try lower(std.testing.allocator, src, null);
    try std.testing.expectEqual(@as(?u8, null), p.counterexample());
    try std.testing.expectEqual(@as(u8, 255), p.body.eval(0));
    try std.testing.expectEqual(@as(u8, 253), p.body.eval(254));
    try std.testing.expectEqual(@as(u8, 255), p.body.eval(255));
}

test "range body refuses other comparisons, captures, nested branching, and invalid arms at source" {
    const cases = [_]struct { expr: []const u8, offending: []const u8 }{
        .{ .expr = "if (byte > 65 and byte < 91) byte else byte", .offending = "> 65" },
        .{ .expr = "if (byte >= 65 and byte <= 91) byte else byte", .offending = "<= 91" },
        .{ .expr = "if (byte >= 65 or byte < 91) byte else byte", .offending = "or byte" },
        .{ .expr = "if (65 >= byte and byte < 91) byte else byte", .offending = "65 >=" },
        .{ .expr = "if (byte >= 65 and other < 91) byte else byte", .offending = "other <" },
        .{ .expr = "if (byte >= 0x41 and byte < 91) byte else byte", .offending = "0x41" },
        .{ .expr = "if (byte >= 6_5 and byte < 91) byte else byte", .offending = "6_5" },
        .{ .expr = "if (byte >= 065 and byte < 91) byte else byte", .offending = "065" },
        .{ .expr = "if (byte >= 65 and byte < 256) byte else byte", .offending = "256" },
        .{ .expr = "if (byte >= 65 and byte < 65) byte else byte", .offending = "65)" },
        .{ .expr = "if (byte >= 0 and byte < 0) byte +% (2 + 3) else byte", .offending = "0)" },
        .{ .expr = "if (byte >= 65 and byte < 91) |value| byte else byte", .offending = "|value|" },
        .{ .expr = "if (byte >= 65 and byte < 91) byte else |err| byte", .offending = "|err|" },
        .{ .expr = "if (byte >= 65 and byte < 91) if (byte >= 1 and byte < 2) byte else byte else byte", .offending = "if (byte >= 1" },
        .{ .expr = "if (byte >= 65 and byte < 91) (byte) else 42", .offending = "42" },
        .{ .expr = "if (byte >= 65 and byte < 91) 42 else byte", .offending = "42" },
        .{ .expr = "if (byte >= 254 and byte < 255) byte +% lowercase(byte) else byte", .offending = "(byte) else" },
        .{ .expr = "if (byte >= 0 and byte < 255) byte else byte +% (2 + 3)", .offending = "+ 3" },
    };
    for (cases) |case| {
        var diag: Diagnostic = .{};
        const src = try std.fmt.allocPrint(std.testing.allocator, "{s}{s}{s}; }}", .{ ascii_contract, ascii_function, case.expr });
        defer std.testing.allocator.free(src);
        try std.testing.expectError(error.UnsupportedSource, lower(std.testing.allocator, src, &diag));
        const offset = (ascii_contract ++ ascii_function).len + std.mem.indexOf(u8, case.expr, case.offending).?;
        try std.testing.expectEqual(offset, diag.offset);
        try std.testing.expectEqual(@as(usize, 2), diag.location(src).line);
    }
}

test "range contract refuses unsupported tokens at the annotation location" {
    const cases = [_]struct { formula: []const u8, offending: []const u8 }{
        .{ .formula = "if 065 <= byte < 91 then byte +% 32 else byte", .offending = "065" },
        .{ .formula = "if 0x41 <= byte < 91 then byte +% 32 else byte", .offending = "0x41" },
        .{ .formula = "if 65 <= byte < 64 then byte +% 32 else byte", .offending = "64" },
        .{ .formula = "if 65 <= byte < 256 then byte +% 32 else byte", .offending = "256" },
        .{ .formula = "if 65 < byte < 91 then byte +% 32 else byte", .offending = "< byte" },
        .{ .formula = "if 65 <= other < 91 then byte +% 32 else byte", .offending = "other" },
        .{ .formula = "if 65 <= byte < 91 then other +% 32 else byte", .offending = "other" },
        .{ .formula = "if 65 <= byte < 91 then byte +% 0x20 else byte", .offending = "0x20" },
        .{ .formula = "if 65 <= byte < 91 then byte +% 32 else other", .offending = "other" },
        .{ .formula = "if 65 <= byte < 91 then byte +% 32 else byte +% 0", .offending = "+% 0" },
    };
    // Zig rejects a raw tab in a doc comment before contract parsing.
    const prefix = "///  @ensures   result == ";
    for (cases) |case| {
        var diag: Diagnostic = .{};
        const src = try std.fmt.allocPrint(std.testing.allocator, "{s}{s}  \n{s}{s}; }}", .{ prefix, case.formula, ascii_function, ascii_body });
        defer std.testing.allocator.free(src);
        try std.testing.expectError(error.UnsupportedContract, lower(std.testing.allocator, src, &diag));
        const offset = prefix.len + std.mem.indexOf(u8, case.formula, case.offending).?;
        try std.testing.expectEqual(offset, diag.offset);
        try std.testing.expectEqual(@as(usize, 1), diag.location(src).line);
    }
}

const importing = "const helper = @import(\"ascii_helper.zig\");\n";
const calling_export = ascii_contract ++ "export fn lowercase(byte: u8) callconv(.c) u8 { return ";
const calling_source = importing ++ calling_export ++ "helper.below(byte) +% 1; }";
const below: HelperFile = .{
    .name = "ascii_helper.zig",
    .src = "// Ordinary comment.\npub fn below(x: u8) u8 { return if (x >= 65 and x < 91) x +% 31 else x +% 255; }\n",
};

test "an imported call takes its meaning from the helper body" {
    var diag: Diagnostic = .{};
    try std.testing.expectEqualStrings(below.name, (try importName(std.testing.allocator, calling_source, &diag)).?);
    try std.testing.expectEqual(@as(?[]const u8, null), try importName(std.testing.allocator, ascii_source, &diag));
    const p = try lowerModule(std.testing.allocator, calling_source, below, null);
    try std.testing.expectEqual(@as(?u8, null), p.counterexample());

    // The same caller, contract and function name with another body.
    const changed: HelperFile = .{ .name = below.name, .src = "pub fn below(x: u8) u8 { return x +% 255; }" };
    const q = try lowerModule(std.testing.allocator, calling_source, changed, null);
    try std.testing.expectEqual(@as(?u8, 65), q.counterexample());
    try std.testing.expectEqual(@as(u8, 65), q.eval(65));

    var out = std.Io.Writer.Allocating.init(std.testing.allocator);
    defer out.deinit();
    try p.emit(&out.writer);
    try std.testing.expect(std.mem.indexOf(u8, out.written(), "(define-fun helper ((x (_ BitVec 8))) (_ BitVec 8) (ite (and (bvuge x (_ bv65 8)) (bvult x (_ bv91 8))) (bvadd x (_ bv31 8)) (bvadd x (_ bv255 8))))\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, out.written(), "(assert (not (= (bvadd (helper x) (_ bv1 8)) (ite ") != null);
    const coq_helper = "Definition helper (x : nat) : nat := (if andb (Nat.leb 65 x) (Nat.ltb x 91) then (x + 31) mod 256 else (x + 255) mod 256).\n";
    out.clearRetainingCapacity();
    try p.emitCoq(&out.writer);
    try std.testing.expect(std.mem.indexOf(u8, out.written(), coq_helper ++ "Definition body (x : nat) : nat := ((helper x) + 1) mod 256.\n") != null);
    // The audit must state its own helper after the library is imported.
    out.clearRetainingCapacity();
    try p.emitCoqAudit(&out.writer);
    try std.testing.expect(std.mem.indexOf(u8, out.written(), "Require Import AtomaProof.\n" ++ coq_helper ++ "Check (AtomaProof.atoma_u8 : ") != null);
}

test "the source identity covers the helper name and every helper byte" {
    const p = try lowerModule(std.testing.allocator, calling_source, below, null);
    const comment = try lowerModule(std.testing.allocator, calling_source, .{ .name = below.name, .src = below.src ++ "//" }, null);
    try std.testing.expect(!std.mem.eql(u8, &p.source_hash, &comment.source_hash));
    const renamed_source = "const helper = @import(\"other.zig\");\n" ++ calling_source[importing.len..];
    const renamed = try lowerModule(std.testing.allocator, renamed_source, .{ .name = "other.zig", .src = below.src }, null);
    try std.testing.expect(!std.mem.eql(u8, &p.source_hash, &renamed.source_hash));
    try std.testing.expectError(error.UnsupportedSource, lowerModule(std.testing.allocator, renamed_source, below, null));
    try std.testing.expectError(error.MissingContract, lower(std.testing.allocator, calling_source, null));
}

test "an importing module refuses other imports and calls at source" {
    const cases = [_]struct { src: []const u8, offending: []const u8, reason: []const u8 }{
        .{ .src = "const helper = @import(\"std\");\n", .offending = "\"std\"", .reason = "package imports" },
        .{ .src = "const helper = @import(\"/tmp/h.zig\");\n", .offending = "\"/tmp", .reason = "without a path" },
        .{ .src = "const helper = @import(\"../h.zig\");\n", .offending = "\"..", .reason = "without a path" },
        .{ .src = "const helper = @import(\"\\x68.zig\");\n", .offending = "\"\\x", .reason = "without a path or an escape" },
        .{ .src = "const helper = @import(\"h-1.zig\");\n", .offending = "\"h-1", .reason = "letters and underscores" },
        .{ .src = "const helper = @import(\".zig\");\n", .offending = "\".zig", .reason = "letters and underscores" },
        .{ .src = "const helper = @embedFile(\"h.zig\");\n", .offending = "@embedFile", .reason = "expected an import" },
        .{ .src = "const helper = @import(\"h.zig\").inner;\n", .offending = ".inner", .reason = "expected an import" },
        .{ .src = importing ++ "const other = @import(\"other.zig\");\n", .offending = "const other", .reason = "exactly one import" },
        .{ .src = calling_source ++ "\nconst other = 1;", .offending = "const other", .reason = "exactly one top-level" },
        .{ .src = importing ++ calling_export ++ "byte; }", .offending = "helper =", .reason = "never called" },
        .{ .src = importing ++ calling_export ++ "helper.below(); }", .offending = "(); }", .reason = "exactly one argument" },
        .{ .src = importing ++ calling_export ++ "helper.below(byte, byte); }", .offending = "(byte, ", .reason = "exactly one argument" },
        .{ .src = importing ++ calling_export ++ "helper.below(7); }", .offending = "7);", .reason = "declared u8 parameter" },
        .{ .src = importing ++ calling_export ++ "helper.below(byte +% 1); }", .offending = "byte +% 1);", .reason = "declared u8 parameter" },
        .{ .src = importing ++ calling_export ++ "helper.below(helper); }", .offending = "helper);", .reason = "declared u8 parameter" },
        .{ .src = importing ++ calling_export ++ "helper.other(byte); }", .offending = "other(", .reason = "does not declare" },
        .{ .src = importing ++ calling_export ++ "helper.a.below(byte); }", .offending = "helper.a", .reason = "only the imported function" },
        .{ .src = importing ++ calling_export ++ "lowercase(byte); }", .offending = "lowercase(byte);", .reason = "recursion" },
        .{ .src = importing ++ calling_export ++ "helper.below(byte) +% helper.below(byte); }", .offending = "helper.below(byte);", .reason = "exactly one call" },
        .{ .src = importing ++ calling_export ++ "if (helper.below(byte) >= 1 and byte < 2) byte else byte; }", .offending = "(byte) >=", .reason = "declared u8 parameter in the guard" },
        .{ .src = "const byte = @import(\"ascii_helper.zig\");\n" ++ calling_export ++ "byte.below(byte); }", .offending = "byte =", .reason = "declared twice" },
        .{ .src = "const lowercase = @import(\"ascii_helper.zig\");\n" ++ calling_export ++ "byte; }", .offending = "lowercase =", .reason = "declared twice" },
    };
    for (cases) |case| {
        var diag: Diagnostic = .{};
        try std.testing.expectError(error.UnsupportedSource, lowerModule(std.testing.allocator, case.src, below, &diag));
        try std.testing.expect(!diag.in_helper);
        try std.testing.expectEqualStrings(case.offending, case.src[diag.offset..][0..case.offending.len]);
        try std.testing.expect(std.mem.indexOf(u8, diag.reason, case.reason) != null);
    }
}

test "a helper holds one public function in the existing expression profile" {
    const cases = [_]struct { src: []const u8, offending: []const u8, reason: []const u8 }{
        .{ .src = "const next = @import(\"next.zig\");\n" ++ below.src, .offending = "const next", .reason = "may not import" },
        .{ .src = "fn below(x: u8) u8 { return x; }", .offending = "fn below", .reason = "declared pub" },
        .{ .src = "/// @ensures result == x +% 0\n" ++ below.src, .offending = "/// @", .reason = "expected a helper" },
        .{ .src = "pub export fn below(x: u8) callconv(.c) u8 { return x; }", .offending = "export", .reason = "expected a helper" },
        .{ .src = "pub fn below(x: u16) u8 { return x; }", .offending = "u16", .reason = "expected a helper" },
        .{ .src = "pub fn below(x: u8, y: u8) u8 { return x +% y; }", .offending = ", y", .reason = "expected a helper" },
        .{ .src = below.src ++ "pub fn other(x: u8) u8 { return x; }", .offending = "pub fn other", .reason = "exactly one top-level" },
        .{ .src = "pub fn below(x: u8) u8 { return below(x); }", .offending = "(x); }", .reason = "unsupported return expression" },
        .{ .src = "pub fn below(x: u8) u8 { return @import(\"next.zig\").next(x); }", .offending = "(x); }", .reason = "unsupported return expression" },
        .{ .src = "pub fn below(x: u8) u8 { return x + 1; }", .offending = "+ 1", .reason = "unsupported return expression" },
        .{ .src = "pub fn below(x: u8) u8 { return 7; }", .offending = "x: u8", .reason = "must use its parameter" },
        .{ .src = "pub fn below(below: u8) u8 { return below; }", .offending = "below: u8", .reason = "shadows" },
        .{ .src = below.src ++ ("//\n;" ** max_tokens), .offending = ";", .reason = "256 tokens" },
    };
    for (cases) |case| {
        var diag: Diagnostic = .{};
        try std.testing.expectError(error.UnsupportedSource, lowerModule(std.testing.allocator, calling_source, .{ .name = below.name, .src = case.src }, &diag));
        try std.testing.expect(diag.in_helper);
        try std.testing.expectEqualStrings(case.offending, case.src[diag.offset..][0..case.offending.len]);
        try std.testing.expect(std.mem.indexOf(u8, diag.reason, case.reason) != null);
    }
    var diag: Diagnostic = .{};
    try std.testing.expectError(error.ParseError, lowerModule(std.testing.allocator, calling_source, .{ .name = below.name, .src = "pub fn (" }, &diag));
    try std.testing.expect(diag.in_helper);
}
