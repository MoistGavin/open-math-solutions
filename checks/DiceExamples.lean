import MSE5158194

open Dice

-- Turn codes are 0,1,2,3 for die 1 east, west, north, south
-- and 4,5,6,7 for die 2 west, east, south, north.
#eval solve (oriented 1 0 0)
#eval solve (oriented 2 0 0)
#eval solve (oriented 3 0 0)
#eval solve sharpBoard
#eval solve (oriented 6 2 18)
#eval solve (oriented 10 2 18)
#eval solve (oriented (-7) 4 0)
