#!/bin/sh

set -e 
DIR=${HOME}/Prog/java/
cd ${DIR}

#./gcj/test.sh
./ijvm/test.sh
./jdbc/test.sh
./slf4j/test.sh
#./bitcoin/test.sh

echo '\nAll java tests completed successfully\n'
