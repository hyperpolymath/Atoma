// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
const helper = @import("../ascii_helper.zig");
/// @ensures result == if 65 <= byte < 91 then byte +% 32 else byte
export fn ascii_lower(byte: u8) callconv(.c) u8 {
    return helper.one_below_lower(byte) +% 1;
}
