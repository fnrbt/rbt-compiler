/// Binary64 math facade delegating to `Rbt.Stdlib.Math`.
module Rbt.Stdlib.Trig

let sin (x: float) = Rbt.Stdlib.Math.sin x
let cos (x: float) = Rbt.Stdlib.Math.cos x
let atan2 (y: float) (x: float) = Rbt.Stdlib.Math.atan2 y x
let acos (x: float) = Rbt.Stdlib.Math.acos x
let pow (x: float) (y: float) = Rbt.Stdlib.Math.pow x y
