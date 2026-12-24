#!/bin/sh

# Requires librhino-java for the JavaScript engine.

set -e 
DIR=${HOME}/Prog/ant/Script
cd ${DIR}

ant

echo '\ntest completed successfully\n'
