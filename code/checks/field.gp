\\ Constants of Section 10 of the paper (losses drawn from one law): the limit of r_4 in Lemma 10.7 (item 4 for random
\\ losses) and the constant 1.95 of its proof; exact or 20-digit evaluations.
\\ Run: gp -q < field.gp > field.out
default(realprecision, 20);
print("Lemma 10.7, the limit of r_4: (10.575/256)^(1/2) = ", sqrt(10.575/256));
print("1 - (1-a)^2 >= 1.95 a for a <= 1/20: at a = 1/20, (1-(1-a)^2)/a = ", (1-(1-1/20)^2)/(1/20));
