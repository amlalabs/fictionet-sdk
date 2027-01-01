import TcpLayer.Lemmas.NoHangs.Fixed.Answer
import TcpLayer.Top.Wake.OwedRequest

/-! # What the layers below put off

`PutOffOnly mem t Q s`: `Q` holds of the addresses and the type of service octet of every row's segment put
off at `t`, and of each reset put off then, as long as TCP's clock stands there: at a later clock TCP offers the
segment again.
Every call but `deferred` and the setting that offers ECN keeps it (`PutOffOnly.kept`, from `HostKept`).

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

/-- The queue of the resets owed stands, and `Q` holds of each that the layers below put off. It says nothing of one behind
another to its address: that one was not offered. -/
def ResetsPutOff (Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  QueueStands mem s ∧ ∀ owed, PutOffReset mem s owed → Q (some owed) owed.ends.network owed.tos

/-- `Q` holds of the addresses and the type of service octet of the segments the layers below put off at `t`, the
clock: of every row's, which does not listen (`Q none`), and of the resets' (`Q (some owed)`). TCP's table can be counted, and TCP
is plain: no segment of it has a mark of ECN in that octet, or a hop limit of zero. -/
structure PutOffOnly (t : Nat) (Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop) (s : Tcp M Bf Rn Rw Ow) : Prop where
  counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n
  rows : PutOffAt t s → ∀ {i row},
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      Marked row → row.incarnation.state ≠ .Listen ∧ Q none row.incarnation.ends.network (rowTos row)
  reset : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 → PutOffAt t s → ResetsPutOff mem Q s
  plain : PlainHost mem s

/-- At `now` TCP offers a segment from and to the addresses `network`, with the octet `tos`: that of a row with both its ends, or
the reset `who`. What is put off was put off then. -/
structure Offers (now : U64) (who : Option Owed) (network : fictionet_proto_tcp.segment.Network) (tos : U8) (s : Tcp M Bf Rn Rw Ow) : Prop where
  fresh : s.deferred_mask ≠ 0#u8 → callTime now ≤ s.clock.val ∧ s.deferred_at = s.clock
  known : ∀ {i row}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
    Marked row → s.deferred_mask ≠ 0#u8
  asks : match s.prepared with
    | .Nothing => False
    | .Reset => ∃ owed, ChosenOwed mem s owed ∧ who = some owed ∧ owed.ends.network = network ∧ owed.tos = tos
    | .Row i => ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) ∧
        HasFourTuple row.incarnation.state ∧ who = none ∧ row.incarnation.ends.network = network ∧ rowTos row = tos

/-- `request` asks IP to carry a segment between the addresses `network`, with the octet `tos`. That for the reset `who`
depends on the reset alone. -/
structure AsksFor (who : Option Owed) (network : fictionet_proto_tcp.segment.Network) (tos : U8)
    (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Prop where
  four : ∀ {source destination}, network = .V4 source destination →
    request.source = .V4 (core.num.U32.to_be_bytes source) ∧ request.destination = .V4 (core.num.U32.to_be_bytes destination)
  six : ∀ {source destination}, network = .V6 source destination →
    request.source = .V6 (core.num.U128.to_be_bytes source) ∧ request.destination = .V6 (core.num.U128.to_be_bytes destination)
  protocol : request.protocol = PROTOCOL
  bare : request.options.len = 0#u8
  tos : request.tos = tos
  lives : request.hop_limit ≠ some 0#u8
  reset : ∀ owed ∈ who, OwedRequest owed request

variable {mem} {t : Nat} {Q Q' : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop} {s s' : Tcp M Bf Rn Rw Ow}

/-- What is offered is a row's, or a reset. -/
theorem Offers.of_row {now : U64} {who network tos} (offers : Offers mem now who network tos s) (row : s.prepared ≠ .Reset) :
    who = none := by
  have asks := offers.asks
  cases prepared : s.prepared with
  | Nothing => rw [prepared] at asks; exact asks.elim
  | Reset => exact absurd prepared row
  | Row => rw [prepared] at asks; exact asks.choose_spec.2.2.1

theorem mask_of_owed (on : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8) : s.deferred_mask ≠ 0#u8 :=
  fun none_ => on (by rw [none_, DEFERRED_OWED_eq]; decide)

theorem ResetsPutOff.kept (put : ResetsPutOff mem Q s) (kept : ResetsKept mem s s') : ResetsPutOff mem Q s' :=
  have ⟨stands, was⟩ := kept put.1
  ⟨stands, fun owed => put.2 owed ∘ was owed⟩

/-- The first reset is put off if one is. -/
theorem PutOffOnly.first (put : PutOffOnly mem t Q s) (laws : TcpStorageLaws mem)
    (on : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8) (now_ : PutOffAt t s) :
    ∃ owed, FirstOwed mem s owed ∧ Q (some owed) owed.ends.network owed.tos := by
  have ⟨stands, holds⟩ := put.reset on now_
  have before := TcpEffect.chosenOwed_pos on
  have ring := stands.ring (owedLaw laws)
  obtain ⟨owed, first⟩ := ring.some 0
  refine ⟨owed, ⟨before.trans_le stands.chosen, _, (owedLaw laws).as_ref _, ?_⟩,
    holds owed ⟨0, before, (owedNth_iff (owedLaw laws)).mpr first, nofun⟩⟩
  rwa [owedAt, ringAt, Nat.add_zero, Nat.mod_eq_of_lt ring.start_lt] at first

/-- What a call that keeps the host keeps. -/
theorem PutOffOnly.kept (put : PutOffOnly mem t Q s) (kept : HostKept mem .any s s') : PutOffOnly mem t Q s' where
  counted := put.counted.imp fun _ => kept.table.count.trans
  rows now_ _ _ read marked := by
    obtain ⟨old, before, mark, -⟩ := kept.table.rows _ _ read
    obtain ⟨was, ends, tos, listens⟩ := mark marked
    have ⟨connects, holds⟩ := put.rows (kept.time now_) before was
    unfold rowTos
    exact ⟨connects ∘ listens, ends ▸ tos ▸ holds⟩
  reset on now_ := by
    obtain ⟨was, resets⟩ := kept.reset on
    exact (put.reset was (kept.time now_)).kept resets
  plain := kept.plain put.plain

/-- The reset that was offered leaves. -/
theorem PutOffOnly.taken {now : U64} {who network tos o} (offers : Offers mem now who network tos s)
    (reset : s.prepared = .Reset)
    {clock} (take : Tcp.take_owed mem { s with clock } = ok (o, s')) (put : PutOffOnly mem t Q { s with clock }) :
    PutOffOnly mem t Q s' := by
  have asks := offers.asks
  rw [reset] at asks
  exact put.kept (take_owed_kept (asks.choose_spec.1.at_clock clock) take)

theorem PutOffOnly.weaker (put : PutOffOnly mem t Q s) (weaker : ∀ who network tos, Q who network tos → Q' who network tos) :
    PutOffOnly mem t Q' s where
  counted := put.counted
  rows now_ _ _ read marked := (put.rows now_ read marked).imp_right (weaker _ _ _)
  reset on now_ := (put.reset on now_).imp_right fun holds owed => weaker _ _ _ ∘ holds owed
  plain := put.plain

/-- Nothing is put off at `t'`. -/
theorem PutOffOnly.other (put : PutOffOnly mem t Q s) {t' : Nat} (other : ¬ PutOffAt t' s) : PutOffOnly mem t' Q' s where
  counted := put.counted
  rows now_ := absurd now_ other
  reset _ now_ := absurd now_ other
  plain := put.plain

/-- Nothing put off: a new TCP, and one told to go on. -/
theorem PutOffOnly.none_ (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (plain : PlainHost mem s) (free : s.deferred_mask = 0#u8) : PutOffOnly mem t Q s where
  counted := counted
  rows now_ := (now_.1 free).elim
  reset on := (mask_of_owed on free).elim
  plain := plain

end TcpTop
