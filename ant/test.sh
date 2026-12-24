#!/bin/sh
# Requires ant, ant-optional, junit4, librhino-java, a JDK and g++.

set -e 
DIR=${HOME}/Prog/ant/
cd ${DIR}

./Available/test.sh
./AntTask/test.sh
./Env/test.sh
./ExecTask/test.sh
./GettingStarted/test.sh
./JavaTask/test.sh
./JNI/test.sh
./Lucene/test.sh
./Script/test.sh

echo '\nAll ant tests completed successfully\n'




