OPENQASM 3;
include "stdgates.inc";
qubit[2] q;
bit[1] c;

reset q[0];
reset q[1];
h q[0];
h q[1];
cz q[0], q[1];

c[0] = measure q[0];
while (!c[0]) {
    h q[0];
    cz q[0], q[1];
    c[0] = measure q[0];
}
