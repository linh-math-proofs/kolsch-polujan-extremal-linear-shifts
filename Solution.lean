module

public import Defs
public import Lane1Disproof

@[expose] public section

namespace KolschPolujan2302

def answer : Bool := false

theorem main_target :
    if answer then ExtremalLinearShiftQuestion
    else ¬ ExtremalLinearShiftQuestion := by
  simp [answer]
  exact Lane1_not_extremalLinearShiftQuestion

end KolschPolujan2302

end
