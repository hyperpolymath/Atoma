// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
// One less than the lowercase form. The caller adds the missing one.
pub fn one_below_lower(byte: u8) u8 {
    return if (byte >= 65 and byte < 91) byte +% 31 else byte +% 255;
}
