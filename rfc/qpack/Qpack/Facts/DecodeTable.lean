module

public import Qpack.Facts.ProtoSpec
public import Qpack.Spec.DecodeTable

section

@[expose] public section

namespace Qpack
/-- Section 3.2.4: absolute index `a` names the entry at position
`insertCount - 1 - a`, newest first. -/
theorem DynTable.getAbs_eq_entry (t : DynTable) (a : Nat) :
    t.getAbs a = if a < t.insertCount then t.entries[t.insertCount - 1 - a]? else none := rfl

end Qpack

end
