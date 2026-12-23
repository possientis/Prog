#!/bin/sh
# need to install agda

set -e 
DIR=${HOME}/Prog/agda
cd ${DIR}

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

status=0
make -j$(nproc --all) || status=$?
cat aop.tmp vfpa.tmp plfa.tmp
if [ "$status" -ne 0 ]; then
    exit "$status"
fi
./clean.sh

echo
echo 'All agda tests completed successfully'
echo



