// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
/// @ensures result == if 65 <= byte < 91 then byte +% 32 else byte
export fn ascii_lower(byte: u8) callconv(.c) u8 {
    return if (byte >= 65 and byte < 91) (byte +% 31) +% 1 else byte;
}
