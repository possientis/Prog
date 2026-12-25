#!/bin/sh

# stop on failure
set -e

# setting up build directories
mkdir -p build/org/artima/greeter
mkdir -p build/greeters

# Compile with full diagnostics and reject new compiler warnings.
javac -Xlint:all -Werror GreetAndForget.java Greet.java -d build
javac -Xlint:all -Werror -cp build greeters/*.java -d build/greeters

# creating run file


echo '#!/bin/sh' > build/run.sh

echo 'set -e' >> build/run.sh 

echo "echo '\n'" >> build/run.sh 

echo 'java Greet greeters Hello Greetings Salutations \
      HowDoYouDo HiTime Surprise'\
      >> build/run.sh

echo "echo '\n'" >> build/run.sh 

echo 'java GreetAndForget greeters Hello Greetings Salutations \
      HowDoYouDo HiTime Surprise'\
      >> build/run.sh

echo "echo '\n'" >> build/run.sh 

chmod +x build/run.sh

