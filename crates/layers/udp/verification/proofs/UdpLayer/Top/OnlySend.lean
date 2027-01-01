import DatagramsInterface.Effect.LeadingNone
import UdpLayer.Effect.Prepare
import UdpLayer.Top.NextLeft
import UdpLayer.Top.Pull

/-! # A table with one datagram to send

`OnlySend`: row `i` holds the only datagram UDP has to send, and nothing waits. Then it is the next to go: `pull` leaves
it, `prepare` heads it, and `emit` writes it and leaves the queue empty. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The socket `sock` of row `i` holds the datagram `m` to send. No other does, nothing waits and no refusal is owed. -/
structure OnlySend (s : Udp X M P R AD) (n i : Usize) (sock : Socket M P) (m : Meta) (met : Slice Meta) (pay : Slice U8) :
    Prop where
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n
  inside : i.val < n.val
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx [m] met pay
  free : sock.waiting = 0#usize
  others : ∀ j other, j.val < n.val → j ≠ i →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some other) → other.tx.len = 0#usize
  unowed : s.send_error = none
  awake : s.deferred_at = core.num.U64.MAX

namespace OnlySend

variable {mem} {s : Udp X M P R AD} {n i : Usize} {sock : Socket M P} {m : Meta} {met : Slice Meta} {pay : Slice U8}
  (lone : OnlySend mem s n i sock m met pay) (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)

include lone

theorem place : [m][sock.waiting.val]? = some m := by rw [lone.free]; rfl

/-- Its entry says how many octets it has. -/
theorem length : (octetsOf pay.val m).length = m.len.val := octetsOf_length _ _ lone.view (List.mem_singleton_self m)

theorem first : Udp.first mem s i = ok (some m) :=
  (first_effect mem s i (some m)).2 (.socket lone.row ((at_view _ _ _ _ lone.view _).trans (congrArg ok lone.place)))

include rows

/-- It is that socket's turn. -/
theorem turn (now : U64) : NextTurn mem s now (some i) s := by
  refine ⟨retry_at_current (.inl lone.awake), ?_⟩
  obtain ⟨found, run, seen⟩ := next_sender_spec mem s n lone.count fun j =>
    let ⟨slot, _, access⟩ := rows.law.agree s.rows j
    ⟨slot, access.row⟩
  cases found with
  | none =>
    have waits : sock.tx.len.val ≤ sock.waiting.val := seen i sock lone.inside lone.row
    rw [lone.free, lone.view.len] at waits
    exact (Nat.not_succ_le_zero _ waits).elim
  | some j =>
    obtain ⟨inside, other, read, more⟩ := seen
    by_cases here : j = i
    · exact here ▸ run
    · have more : other.waiting.val < other.tx.len.val := more
      rw [lone.others j other inside here read] at more
      exact (Nat.not_lt_zero _ more).elim

variable {source : fictionet_core.addresses.Address}

/-- A pull leaves it, when it may go. -/
theorem pull (now : U64) (named : unspecified_source mem m s.bootstrap = ok false)
    (sendable : Udp.sendable mem s m = ok true) :
    Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      mem s now = ok (.Nothing, s) :=
  udp_pull_sendable mem now lone.unowed lone.awake (lone.turn rows now).next lone.first named sendable

/-- `prepare` heads it, when it may go. -/
theorem prepare (now : U64) (named : unspecified_source mem m s.bootstrap = ok false)
    (sendable : Udp.sendable mem s m = ok true) (from_ : resolved m.local s.source4 s.source6 = ok source) {len : Usize}
    (total : HEADER + m.len = ok len) {requested : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (asked : send_of source m.remote m.entry len false = ok requested) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
      ok (some { len, requested, least := 0#usize }, { s with chosen := i }) :=
  prepare_of_prepares mem
    (.ready lone.unowed (lone.turn rows now) lone.first (.sourced named sendable) named from_ total asked)

variable
  (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
  (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)

include metas payloads

/-- `emit` writes one without options, and leaves its socket nothing to send. -/
theorem emit (now : U64) (named : unspecified_source mem m s.bootstrap = ok false)
    (from_ : resolved m.local s.source4 s.source6 = ok source) {addrs : Udp.IpAddrs} (sameIp : SameIp source m.remote addrs)
    {port : U16} {check : SourceCheck} {tos : U8} {ttl : Option U8} {df : fictionet_interface_datagrams.DfMode}
    (entry : m.entry = .Outbound port check tos ttl df .NONE) {len : Usize} (total : HEADER + m.len = ok len)
    (small : len.val ≤ Udp.maxLength) {out : Slice U8} (size : out.length = len.val) :
    ∃ s' wire tx, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem { s with chosen := i } now out =
        ok (s', wire) ∧
      Emitted mem { s with chosen := i } s' [] ⟨port.val, m.port.val, octs (octetsOf pay.val m)⟩ addrs wire ∧
      OneRow mem s { s with rows := s'.rows } i sock { sock with tx } ∧ tx.len = 0#usize := by
  have within : i.val < Usize.max := lone.inside.trans_le (by have := n.hBounds; scalar_tac)
  have none_ : (optionsOf m).val = 0 := by simp [optionsOf, entry, DatagramsEffect.none_len]
  obtain ⟨s', wire, run, emitted⟩ := udp_emit_from (now := now) (s := { s with chosen := i }) rows metas payloads
    (fun first => ⟨false, first_boots_of mem first (boots_false_of mem _ m named), from_⟩) within lone.row lone.view
    lone.place entry (none_ ▸ Nat.zero_le _) sameIp total small size
  rw [none_, List.take_zero, List.drop_zero, List.map_nil] at emitted
  obtain ⟨_, tx, left_⟩ := emitted.left_
  obtain rfl := Option.some.inj (Library.ok_inj (left_.row.read.symm.trans lone.row))
  refine ⟨s', wire, tx, run, emitted, ⟨rfl, left_.row.count, lone.row, left_.row.written, left_.row.other⟩, ?_⟩
  obtain ⟨es, _, _, out_⟩ := left_.removed metas payloads lone.view (List.getElem?_eq_some_iff.1 lone.place).1
  have none_ := out_.others
  rw [lone.free] at none_
  obtain rfl := List.map_eq_nil_iff.1 none_
  exact UScalar.eq_of_val_eq out_.view.len

end OnlySend

#print axioms OnlySend.pull
#print axioms OnlySend.prepare
#print axioms OnlySend.emit

end UdpLayerTop
