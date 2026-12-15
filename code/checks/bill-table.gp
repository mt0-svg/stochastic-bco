\\ The powers of d in Table 2 of the paper (the bill of the learner of the middle range), up to powers of
\\ L = ln(2d/G). Every quantity is an exponent of d. A monomial [e_d, e_kappa, e_R, e_K, e_D, s_G] stands for
\\ d^e_d kappa^e_kappa R^e_R K^e_K D_1^e_D G^(-s_G), evaluated at kappa = d^(1/6), R = K = d^(1/2), D_1 = d and, for
\\ the rows with a power of G, at the top of the range G = d^(-5/12), where they are largest.
\\ A failure row is its probability times 2G times N_path, with N_path = K^3 d R^2/h^2 the plays of a path and
\\ h = kappa G/40; the confidences are delta_1 = delta_ref = G^2/d^4, and n_1 = d^3/(kappa G)^2 up to logarithms.
\\ Run: gp -q < bill-table.gp > bill-table.out
exg(m) = m[1] + m[2]/6 + m[3]/2 + m[4]/2 + m[5] + m[6]*5/12;
{
R = [
 ["anchor: d^3/kappa",                                    [3,-1,0,0,0,0]],
 ["reference value: G h k_ref N_ref ~ G/h ~ 1/kappa (times L)",[0,-1,0,0,0,0]],
 ["samplers: K kappa^2 d R^2",                             [1,2,2,1,0,0]],
 ["solves: K^2 d R^2/kappa",                               [1,-1,2,2,0,0]],
 ["final phase: kappa^2 d R^2",                            [1,2,2,0,0,0]],
 ["failure of the reference value: G K^3 R^2/(d^3 kappa^2)", [-3,-2,2,3,0,-1]],
 ["failure of the frame, delta_1: G K^3 R^2/(d^3 kappa^2)",  [-3,-2,2,3,0,-1]],
 ["failure of the frame, C/n_1: G K^3 R^2/d^2",             [-2,0,2,3,0,-1]]
];
}
{
for (i = 1, #R, printf("%-60s %6s\n", R[i][1], Str(exg(R[i][2]))));
}
print("failure of the frame (the larger term): ", max(exg(R[7][2]), exg(R[8][2])));
print("largest row: ", vecmax(vector(#R, i, exg(R[i][2]))), "  (17/6 = ", 17/6, ")");
