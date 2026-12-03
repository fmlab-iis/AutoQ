OPENQASM 3;
include "stdgates.inc";
qubit[2] qb;

h qb[0];
cx qb[0], qb[1];
