OPENQASM 3;
include "stdgates.inc";
qubit[3] qb;
bit[2] outcome;

h qb[0];
h qb[1];
cx qb[1], qb[2];
cx qb[0], qb[1];
h qb[0];
outcome[1] = measure qb[1];
if (outcome[1]) {
    z qb[2];
}
outcome[0] = measure qb[0];
if (outcome[0]) {
    x qb[2];
}
