#!/bin/sh
# need to install agda

set -e 
DIR=${HOME}/Prog/agda
cd "$DIR"

echo
echo 'testing agda'
echo

#echo
#echo "testing agda hello world..."
#agda --compile -v0 hello-world.agda
#./hello-world
#./clean.sh
#echo "hello world test completed successfully"
#echo

# Leave one available CPU free when possible. Child makes share this budget.
jobs=$(nproc)
if [ "$jobs" -gt 1 ]; then
    jobs=$((jobs - 1))
fi

status=0
make -j"$jobs" || status=$?
cat aop.tmp vfpa.tmp plfa.tmp
if [ "$status" -ne 0 ]; then
    exit "$status"
fi
./clean.sh

echo
echo 'All agda tests completed successfully'
echo



