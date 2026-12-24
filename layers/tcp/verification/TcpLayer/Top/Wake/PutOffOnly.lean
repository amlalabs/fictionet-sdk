import TcpLayer.Lemmas.NoHangs.Fixed.HostKept

/-! # What the layers below put off

`PutOffOnly mem t Q s`: `Q` holds of the addresses of every segment put off at `t`. Every call but `deferred`
keeps it (`PutOffOnly.kept`, from `HostKept`).

`PutOff` says that one connection is put off. It cannot say this, which is of every segment, a reset TCP owes
included, and of its addresses. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerNoHangs TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `Q` holds of the addresses of every segment the layers below put off at `t`: a row's, or the first
reset TCP owes. None was put off later. -/
structure PutOffOnly (t : Nat) (Q : fictionet_proto_tcp.segment.Network → Prop) (s : Tcp M Bf Rn Rw Ow) : Prop where
  past : s.deferred_mask ≠ 0#u8 → s.deferred_at.val ≤ t
  rows : s.deferred_mask ≠ 0#u8 → s.deferred_at.val = t → ∀ {i row},
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      Marked row → Q row.incarnation.ends.network
  reset : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 → s.deferred_at.val = t →
    ∃ owed, FirstOwed mem s owed ∧ Q owed.ends.network

/-- TCP offers a segment from and to the addresses `network` at `t`, and nothing is put off from
before `t`. -/
structure Offers (t : Nat) (network : fictionet_proto_tcp.segment.Network) (s : Tcp M Bf Rn Rw Ow) : Prop where
  clock : s.clock.val ≤ t
  fresh : s.deferred_mask ≠ 0#u8 → s.deferred_at.val = t
  asks : match s.prepared with
    | .Nothing => False
    | .Reset => ∃ owed, FirstOwed mem s owed ∧ owed.ends.network = network
    | .Row i => ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) ∧
        row.incarnation.ends.network = network

variable {mem} {t : Nat} {Q Q' : fictionet_proto_tcp.segment.Network → Prop} {s s' : Tcp M Bf Rn Rw Ow}

theorem mask_of_owed (on : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8) : s.deferred_mask ≠ 0#u8 :=
  fun none_ => on (by rw [none_, DEFERRED_OWED_eq]; decide)

/-- Every call but `deferred` keeps it. -/
theorem PutOffOnly.kept (put : PutOffOnly mem t Q s) (kept : HostKept mem s s') : PutOffOnly mem t Q s' where
  past on := (kept.time on).2 ▸ put.past (kept.time on).1
  rows on now_ _ _ read marked := by
    obtain ⟨old, before, mark⟩ := kept.table.marks _ _ read
    obtain ⟨was, same⟩ := mark marked
    exact same ▸ put.rows (kept.time on).1 ((kept.time on).2 ▸ now_) before was
  reset on now_ := by
    obtain ⟨was, first⟩ := kept.reset on
    obtain ⟨owed, before, holds⟩ := put.reset was ((kept.time (mask_of_owed on)).2 ▸ now_)
    exact ⟨owed, first _ before, holds⟩

theorem PutOffOnly.weaker (put : PutOffOnly mem t Q s) (weaker : ∀ network, Q network → Q' network) :
    PutOffOnly mem t Q' s where
  past := put.past
  rows on now_ _ _ read marked := weaker _ (put.rows on now_ read marked)
  reset on now_ := (put.reset on now_).imp fun _ => And.imp_right (weaker _)

/-- Nothing is put off yet at a later time. -/
theorem PutOffOnly.later {t' : Nat} (put : PutOffOnly mem t Q s) (later : t < t') : PutOffOnly mem t' Q' s where
  past on := (put.past on).trans later.le
  rows on now_ := absurd (put.past on) (by omega)
  reset on now_ := absurd (put.past (mask_of_owed on)) (by omega)

/-- Nothing put off: a new TCP, and one told to go on. -/
theorem PutOffOnly.none_ (free : s.deferred_mask = 0#u8) : PutOffOnly mem t Q s where
  past on := (on free).elim
  rows on := (on free).elim
  reset on := (mask_of_owed on free).elim

end TcpTop
