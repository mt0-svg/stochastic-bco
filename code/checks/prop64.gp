\\ The numbers printed in the proof of Proposition 6.4 of the paper (the regime of the solve), at its constants
\\ C_a = 12, omega = 16e-12, c_rho = 64e-12, c_sigma = 1, c_sh = 1e-11, beta_0 = 3/2, gamma_max = 1, and at the corner
\\ K = 8, m_P = 2, H_cap = 14.5, h = 1 of the window, where the proof evaluates its decreasing bounds.
\\ Each line gives the quantity, its value, the number the paper prints and the direction in which the paper uses it:
\\ "upper" when the paper prints a number at least the value, "lower" when at most, "equal" when the value is exact.
\\ A line ends in OK when the printed number is on the safe side, and in FAIL otherwise.
\\ Run: gp -q < prop64.gp > prop64.out
default(realprecision, 40);
nfail = 0;
chk(name, val, printed, dir) = {
  my(ok = if (dir == "upper", val <= printed, if (dir == "lower", val >= printed, val == printed)));
  if (!ok, nfail++);
  if (printed == 0, printf("%s: %.12g  (paper %s 0)  %s\n", name, val, dir, if (ok, "OK", "FAIL")),
    printf("%s: %.12g  (paper %s %.6g)  %s\n", name, val, dir, printed, if (ok, "OK", "FAIL")));
};

Ca = 12; om = 16/10^12; csh = 1/10^11; cs = 1; K = 8; mP = 2; Hcap = 29/2; b0 = 3/2;
D2 = (6*Ca^2 + 16)/om; D0 = sqrt(D2);
print("Constants");
chk("Delta_0^2 = (6 C_a^2 + 16)/omega", D2, 55*10^12, "equal");
chk("r_max >= 3 Delta_0 (r_max = 1/K + 3 Delta_0, 0 < 1/K <= 1/8)", 3*D0, 222485*10^2, "lower");
chk("r_max <= 3 Delta_0 + 1/8", 3*D0 + 1/8, 222486*10^2, "upper");
chk("omega c_sh", om*csh, 16/10^23, "equal");

print("\n(a) The levels");
u = K/csh;
chk("u = K/c_sh at K = 8", u, 8*10^11, "equal");
\\ j_1 <= 2 log2 u + 1, so 4(1 + 6 j_1) <= 4(7 + 12 log2 u); u - 4(7 + 12 log2 u) increases for u >= 48/log(2).
chk("u - 4(7 + 12 log2 u) at u = 8e11 (must be >= 0)", u - 4*(7 + 12*log(u)/log(2)), 0, "lower");
j1min = ceil(2*log(u)/log(2));
chk("j_1 >= ceil(2 log2 u) at u = 8e11", j1min, 80, "lower");
chk("1 + 6 j_1 at j_1 = 80", 1 + 6*80, 481, "equal");

print("\n(a) The screen's parameter and the range");
chk("1/128 + 1/2 + 1/4 + 1/4 + 1/2 (shares of V_s in Q_beta^2/5)", 1/128 + 1/2 + 1/4 + 1/4 + 1/2, 1.508, "upper");
chk("5 * 1.508", 5*1.508, 8, "upper");
chk("ln(153 * 8/(omega c_sh)^2)", log(153*8/(om*csh)^2), 107.5, "upper");
chk("t >= ln(153 K^2 Q^2/(omega c_sh)^2) at K = 8, Q = 2", log(153*K^2*4/(om*csh)^2), 100, "lower");
chk("1 + 1 + 3 + 108/64 + 9/8 (constant part of Gamma^2/V_s)", 1 + 1 + 3 + 108/64 + 9/8, 7.82, "upper");
chk("2/15 (coefficient of B_1^2)", 2/15, 0.134, "upper");
chk("(2/15)/32 + 2/15 + 1/10 (coefficient of t B_1^2)", (2/15)/32 + 2/15 + 1/10, 0.238, "upper");
\\ With B_1 <= 7 sqrt(t): Gamma^2/V_s <= 7.82 + 49 t (0.134 + 0.238 t), and this over t^2 decreases in t.
chk("(7.82 + 49 t (0.134 + 0.238 t))/t^2 at t = 100", (7.82 + 49*100*(0.134 + 0.238*100))/100^2, 26, "upper");

print("\n(a) The last row");
chk("H_cap >= (B_2 + 1)/h + beta_0 with B_2 >= 12, h <= 1", 12 + 1 + b0, Hcap, "equal");
Vlow = 8*(3*D0)^2*K^3*mP^2*Hcap^2/cs;
chk("V_s >= 8 r_max^2 K^3 m_P^2 H_cap^2/c_sigma at r_max = 3 Delta_0", Vlow, 1.70*10^21, "lower");
V = 1.70*10^21;

print("\n(G)");
cG = om*csh*sqrt(26)/(8*481*D0);
chk("omega c_sh sqrt(26)/(8 * 481 Delta_0)", cG, 2.86/10^32, "upper");
tb = 2*log(K) + log(V) + 107.5;
chk("2.86e-32 (2 ln K + ln V + 107.5)/(K V^(1/2)) at K = 8, V = 1.70e21", 2.86/10^32*tb/(K*sqrt(V)), 1.4/10^41, "upper");

print("\n(X)");
chk("7 + 12 log2(1/c_sh) (constant of the bound on 1 + 6 j_1)", 7 + 12*log(1/csh)/log(2), 445.5, "upper");
chk("12/ln 2 (coefficient of ln K)", 12/log(2), 17.32, "upper");
jb = 445.5 + 17.32*log(K);
Lb = log(4*D2) + log(4*jb*K/csh) + 1;
chk("L_{j_0} <= ln(4 Delta_0^2) + ln(4(445.5 + 17.32 ln K) K/c_sh) + 1 at K = 8", Lb, 69.0, "upper");
chk("the same bound at K = 8, from below (its least value on K >= 8)", Lb, 68.9, "lower");
chk("17 c_sh 69.0^2/(2 * 481 K Delta_0^2) at K = 8", 17*csh*69.0^2/(2*481*K*D2), 1.92/10^24, "upper");
chk("16.01 * 2.86e-32 * 69.0 t/(K V^(1/2)) at K = 8, V = 1.70e21", 16.01*2.86/10^32*69.0*tb/(K*sqrt(V)), 1.6/10^38, "upper");
chk("t at K = 8, V = 1.70e21 (2 ln K + ln V + 107.5), from below", tb, 160, "lower");
chk("K times the log-derivative of the L bound: (1 + 17.32/481)/68.9", (1 + 17.32/481)/68.9, 0.016, "upper");
chk("K times the log-derivative of t: 2/160", 2/160, 0.013, "upper");

print("\n(D)");
chk("ln(4 Delta_0^2 * 2) + 2 ln(1/c_sh) + 1 (constant of the bound on L_{j_1})", log(8*D2) + 2*log(1/csh) + 1, 85.4, "upper");
chk("3 c_sh (85.4 + 2 ln K)/(K Delta_0) at K = 8", 3*csh*(85.4 + 2*log(K))/(K*D0), 4.53/10^17, "upper");
chk("c_sh 69.0/(2 * 481 K * 4 Delta_0^2) at K = 8 (first term)", csh*69.0/(2*481*K*4*D2), 1/10^27, "upper");

print("\n(C)");
chk("m_P^2 H_cap at m_P = 2, H_cap = 14.5", mP^2*Hcap, 58, "equal");
chk("(1 + 58)/58", 59/58, 1.02, "upper");
chk("1.02 omega c_sh/(64 * 481 r_max K H_cap) at r_max = 2.22485e7, K = 8, H_cap = 14.5", 1.02*om*csh/(64*481*222485*10^2*K*Hcap), 2.1/10^36, "upper");

print("\n(b)");
chk("120 * 25 (the row 120 K^2/(c_rho d), C_0 = 25 L)", 120*25, 3000, "equal");
chk("240 * 4 (the row 240 K^2/d, K^2 <= 4 C_0 d/c_R^2)", 240*4, 960, "equal");
chk("960 * 25/c_R^2 at c_R = 1e9", 960*25/10^18, 1.3/10^11, "upper");
chk("2^3 (K^3/(d R^2) <= 8 C_0^(5/2)/(c_R^5 d^(1/2)))", 2^3, 8, "equal");

printf("\nFAIL lines: %d\n", nfail);
