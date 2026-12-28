# Runs a build of StepCost over every fold and shape. $1 is the program.
for foldName in decimal clock float; do
  "$1" $foldName short 500000 7 +RTS -A64m
  "$1" $foldName long 20000000 7 +RTS -A64m
done
