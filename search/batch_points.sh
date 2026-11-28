#!/bin/bash
for a in "6 12 4 1200 oddcap 3" "6 15 4 1200 oddcap 3" "7 12 4 1800 oddcap 3" "7 15 4 1800 oddcap 3" "5 12 4 1200 gen 3" "6 12 4 1800 gen 3"; do
  timeout 2000 python3 points_T.py $a | cut -c1-2000
done
