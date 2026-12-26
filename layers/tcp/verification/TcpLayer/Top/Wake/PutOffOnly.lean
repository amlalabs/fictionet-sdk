import TcpLayer.Lemmas.NoHangs.Fixed.HostKept

/-! # What the layers below put off

`PutOffOnly mem t Q s`: `Q` holds of the addresses and the type of service octet of every segment put off at `t`.
Every call but `deferred` keeps it (`PutOffOnly.kept`, from `HostKept`).

`PutOff` says that one connection is put off. It cannot say this, which is of every segment, a reset TCP owes
included, and of its addresses. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerNoHangs TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The type of service octet of a row's segments, without the ECN field. -/
def rowTos (row : conn.Conn Bf Rn) : U8 := row.settings.tos &&& 252#u8

/-- `Q` holds of the addresses and the type of service octet of every segment the layers below put off at `t`: a row's,
or the first reset TCP owes. TCP's table can be counted. -/
structure PutOffOnly (t : Nat) (Q : fictionet_proto_tcp.segment.Network → U8 → Prop) (s : Tcp M Bf Rn Rw Ow) : Prop where
  counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n
  rows : s.deferred_mask ≠ 0#u8 → s.deferred_at.val = t → ∀ {i row},
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      Marked row → Q row.incarnation.ends.network (rowTos row)
  reset : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 → s.deferred_at.val = t →
    ∃ owed, FirstOwed mem s owed ∧ Q owed.ends.network owed.tos

/-- At `now` TCP offers a segment from and to the addresses `network`, with the octet `tos`. What is put off was put off then. -/
structure Offers (now : U64) (network : fictionet_proto_tcp.segment.Network) (tos : U8) (s : Tcp M Bf Rn Rw Ow) : Prop where
  fresh : s.deferred_mask ≠ 0#u8 → callTime now ≤ s.clock.val ∧ s.deferred_at = s.clock
  known : ∀ {i row}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
    Marked row → s.deferred_mask ≠ 0#u8
  asks : match s.prepared with
    | .Nothing => False
    | .Reset => ∃ owed, FirstOwed mem s owed ∧ owed.ends.network = network ∧ owed.tos = tos
    | .Row i => ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) ∧
        row.incarnation.ends.network = network ∧ rowTos row = tos

/-- No connection may use ECN, and no hop limit that TCP names is zero. -/
structure Plain (s : Tcp M Bf Rn Rw Ow) : Prop where
  rows : ∀ {i row}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
    row.incarnation.agreed.ecn = .Off ∧ row.settings.hop_limit ≠ some 0#u8
  reset : ∀ {owed}, FirstOwed mem s owed → owed.hop_limit ≠ some 0#u8

/-- `request` asks IP to carry a segment between the addresses `network`, with the octet `tos`. -/
structure AsksFor (network : fictionet_proto_tcp.segment.Network) (tos : U8)
    (request : fictionet_interface_datagrams.IpSend U32 Unit) : Prop where
  four : ∀ {source destination}, network = .V4 source destination →
    request.source = .V4 (core.num.U32.to_be_bytes source) ∧ request.destination = .V4 (core.num.U32.to_be_bytes destination)
  tos : request.tos = tos
  lives : request.hop_limit ≠ some 0#u8

variable {mem} {t : Nat} {Q Q' : fictionet_proto_tcp.segment.Network → U8 → Prop} {s s' : Tcp M Bf Rn Rw Ow}

theorem mask_of_owed (on : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8) : s.deferred_mask ≠ 0#u8 :=
  fun none_ => on (by rw [none_, DEFERRED_OWED_eq]; decide)

/-- Every call but `deferred` keeps it. -/
theorem PutOffOnly.kept (put : PutOffOnly mem t Q s) (kept : HostKept mem s s') : PutOffOnly mem t Q s' where
  counted := put.counted.imp fun _ => kept.table.count.trans
  rows on now_ _ _ read marked := by
    obtain ⟨old, before, mark⟩ := kept.table.marks _ _ read
    obtain ⟨was, ends, tos⟩ := mark marked
    unfold rowTos
    exact ends ▸ tos ▸ put.rows (kept.time on).1 ((kept.time on).2 ▸ now_) before was
  reset on now_ := by
    obtain ⟨was, first⟩ := kept.reset on
    obtain ⟨owed, before, holds⟩ := put.reset was ((kept.time (mask_of_owed on)).2 ▸ now_)
    exact ⟨owed, first _ before, holds⟩

theorem PutOffOnly.weaker (put : PutOffOnly mem t Q s) (weaker : ∀ network tos, Q network tos → Q' network tos) :
    PutOffOnly mem t Q' s where
  counted := put.counted
  rows on now_ _ _ read marked := weaker _ _ (put.rows on now_ read marked)
  reset on now_ := (put.reset on now_).imp fun _ => And.imp_right (weaker _ _)

/-- What was put off before `t'` was not put off at `t'`. -/
theorem PutOffOnly.earlier (put : PutOffOnly mem t Q s) {t' : Nat}
    (past : s.deferred_mask ≠ 0#u8 → s.deferred_at.val < t') : PutOffOnly mem t' Q' s where
  counted := put.counted
  rows on now_ := absurd now_ (past on).ne
  reset on now_ := absurd now_ (past (mask_of_owed on)).ne

/-- Nothing put off: a new TCP, and one told to go on. -/
theorem PutOffOnly.none_ (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (free : s.deferred_mask = 0#u8) : PutOffOnly mem t Q s where
  counted := counted
  rows on := (on free).elim
  reset on := (mask_of_owed on free).elim

end TcpTop
