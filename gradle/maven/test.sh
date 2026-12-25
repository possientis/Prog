#!/bin/sh

set -e 
DIR=${HOME}/Prog/gradle/maven/
cd ${DIR}

./clean.sh
gradle init # sets up the Gradle build from pom.xml
gradle build
java -cp build/libs/simple-1.0-SNAPSHOT.jar org.sonatype.mavenbook.App
./clean.sh

echo '\ntest completed successfully\n'
