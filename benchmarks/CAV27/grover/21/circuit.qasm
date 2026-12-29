OPENQASM 3;
include "stdgates.inc";
qubit[40] qb;
bit[40] outcome;

// line 1: q := H^{(x)d} q
h qb[0];
h qb[1];
h qb[2];
h qb[3];
h qb[4];
h qb[5];
h qb[6];
h qb[7];
h qb[8];
h qb[9];
h qb[10];
h qb[11];
h qb[12];
h qb[13];
h qb[14];
h qb[15];
h qb[16];
h qb[17];
h qb[18];
h qb[19];
h qb[20];

// line 2: while M[r] = 1 do   (M0 = |R><R|: outcome 1 exits the loop)
outcome[21] = measure qb[21];
while (!outcome[21]) {
// line 3: q := U_omega q  (phase flip on the marked items 00x)
x qb[0];
x qb[1];
cz qb[0], qb[1];
x qb[0];
x qb[1];
// line 4: q := H^{(x)d} q
h qb[0];
h qb[1];
h qb[2];
h qb[3];
h qb[4];
h qb[5];
h qb[6];
h qb[7];
h qb[8];
h qb[9];
h qb[10];
h qb[11];
h qb[12];
h qb[13];
h qb[14];
h qb[15];
h qb[16];
h qb[17];
h qb[18];
h qb[19];
h qb[20];
// line 5: q := Ph q,  Ph = 2|0><0| - I = -(X^n . C^{n-1}Z . X^n)
x qb[0];
x qb[1];
x qb[2];
x qb[3];
x qb[4];
x qb[5];
x qb[6];
x qb[7];
x qb[8];
x qb[9];
x qb[10];
x qb[11];
x qb[12];
x qb[13];
x qb[14];
x qb[15];
x qb[16];
x qb[17];
x qb[18];
x qb[19];
x qb[20];
h qb[20];
ccx qb[0], qb[1], qb[22];
ccx qb[22], qb[2], qb[23];
ccx qb[23], qb[3], qb[24];
ccx qb[24], qb[4], qb[25];
ccx qb[25], qb[5], qb[26];
ccx qb[26], qb[6], qb[27];
ccx qb[27], qb[7], qb[28];
ccx qb[28], qb[8], qb[29];
ccx qb[29], qb[9], qb[30];
ccx qb[30], qb[10], qb[31];
ccx qb[31], qb[11], qb[32];
ccx qb[32], qb[12], qb[33];
ccx qb[33], qb[13], qb[34];
ccx qb[34], qb[14], qb[35];
ccx qb[35], qb[15], qb[36];
ccx qb[36], qb[16], qb[37];
ccx qb[37], qb[17], qb[38];
ccx qb[38], qb[18], qb[39];
ccx qb[39], qb[19], qb[20];
ccx qb[38], qb[18], qb[39];
ccx qb[37], qb[17], qb[38];
ccx qb[36], qb[16], qb[37];
ccx qb[35], qb[15], qb[36];
ccx qb[34], qb[14], qb[35];
ccx qb[33], qb[13], qb[34];
ccx qb[32], qb[12], qb[33];
ccx qb[31], qb[11], qb[32];
ccx qb[30], qb[10], qb[31];
ccx qb[29], qb[9], qb[30];
ccx qb[28], qb[8], qb[29];
ccx qb[27], qb[7], qb[28];
ccx qb[26], qb[6], qb[27];
ccx qb[25], qb[5], qb[26];
ccx qb[24], qb[4], qb[25];
ccx qb[23], qb[3], qb[24];
ccx qb[22], qb[2], qb[23];
ccx qb[0], qb[1], qb[22];
h qb[20];
x qb[0];
x qb[1];
x qb[2];
x qb[3];
x qb[4];
x qb[5];
x qb[6];
x qb[7];
x qb[8];
x qb[9];
x qb[10];
x qb[11];
x qb[12];
x qb[13];
x qb[14];
x qb[15];
x qb[16];
x qb[17];
x qb[18];
x qb[19];
x qb[20];
x qb[0];
z qb[0];
x qb[0];
z qb[0];
// line 6: q := H^{(x)d} q
h qb[0];
h qb[1];
h qb[2];
h qb[3];
h qb[4];
h qb[5];
h qb[6];
h qb[7];
h qb[8];
h qb[9];
h qb[10];
h qb[11];
h qb[12];
h qb[13];
h qb[14];
h qb[15];
h qb[16];
h qb[17];
h qb[18];
h qb[19];
h qb[20];
// line 7: r := U_+ r  (R = 1: increment of the 1-qubit counter)
x qb[21];
outcome[21] = measure qb[21];
}  // line 8: od

// line 9: if (box m . N[q] = m -> skip) fi  (measure q in the computational basis)
outcome[0] = measure qb[0];
if (outcome[0]) {
}
outcome[1] = measure qb[1];
if (outcome[1]) {
}
outcome[2] = measure qb[2];
if (outcome[2]) {
}
outcome[3] = measure qb[3];
if (outcome[3]) {
}
outcome[4] = measure qb[4];
if (outcome[4]) {
}
outcome[5] = measure qb[5];
if (outcome[5]) {
}
outcome[6] = measure qb[6];
if (outcome[6]) {
}
outcome[7] = measure qb[7];
if (outcome[7]) {
}
outcome[8] = measure qb[8];
if (outcome[8]) {
}
outcome[9] = measure qb[9];
if (outcome[9]) {
}
outcome[10] = measure qb[10];
if (outcome[10]) {
}
outcome[11] = measure qb[11];
if (outcome[11]) {
}
outcome[12] = measure qb[12];
if (outcome[12]) {
}
outcome[13] = measure qb[13];
if (outcome[13]) {
}
outcome[14] = measure qb[14];
if (outcome[14]) {
}
outcome[15] = measure qb[15];
if (outcome[15]) {
}
outcome[16] = measure qb[16];
if (outcome[16]) {
}
outcome[17] = measure qb[17];
if (outcome[17]) {
}
outcome[18] = measure qb[18];
if (outcome[18]) {
}
outcome[19] = measure qb[19];
if (outcome[19]) {
}
outcome[20] = measure qb[20];
if (outcome[20]) {
}
// line 10: assert(q, sum_i |s_i><s_i|)  is checked against post.hsl
