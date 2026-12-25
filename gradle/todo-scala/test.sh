#!/bin/sh

set -e 
DIR=${HOME}/Prog/gradle/todo-scala
cd ${DIR}

gradle clean build
# not testing program
gradle clean

echo '\ntest completed successfully\n'
