.PHONY: all aop.tmp vfpa.tmp plfa.tmp

all: aop.tmp vfpa.tmp plfa.tmp

aop.tmp:  
	sh ./aop/test.sh > aop.tmp 2>&1

vfpa.tmp: 
	+sh ./vfpa/test.sh > vfpa.tmp 2>&1

plfa.tmp:
	+sh ./plfa/test.sh	> plfa.tmp 2>&1
