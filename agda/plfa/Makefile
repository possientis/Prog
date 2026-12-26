# Each Agda check also builds imports, so concurrent checks would share outputs.
.NOTPARALLEL:

AGDA_STDLIB ?= /usr/share/agda-stdlib/src
AGDA = agda -i . -i "$(AGDA_STDLIB)"

all:					std.agdai \
						induction.agdai \
						relations.agdai \
						bin.agdai \
						equality.agdai \
						isomorphism.agdai \
						connectives.agdai \
						negation.agdai \
						quantifiers.agdai \
						decidable.agdai \
						lists.agdai \
						lambda.agdai \
						properties.agdai


std.agdai:				std.agda
	$(AGDA) -v0 std.agda


induction.agdai: 		induction.agda
	$(AGDA) -v0 induction.agda


relations.agdai:		relations.agda
	$(AGDA) -v0 relations.agda


bin.agdai:				bin.agda
	$(AGDA) -v0 bin.agda


equality.agdai:			equality.agda
	$(AGDA) -v0 equality.agda


isomorphism.agdai:		isomorphism.agda
	$(AGDA) -v0 isomorphism.agda


connectives.agdai:		connectives.agda
	$(AGDA) -v0 connectives.agda


negation.agdai:			negation.agda
	$(AGDA) -v0 negation.agda


quantifiers.agdai:		quantifiers.agda
	$(AGDA) -v0 quantifiers.agda


decidable.agdai:		decidable.agda
	$(AGDA) -v0 decidable.agda

lists.agdai:			lists.agda
	$(AGDA) -v0 lists.agda
						
lambda.agdai:			lambda.agda
	$(AGDA) -v0 lambda.agda
	
properties.agdai:		properties.agda
	$(AGDA) -v0 properties.agda
