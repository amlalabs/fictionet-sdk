import UdpLayer.Step.Prepare
import UdpLayer.Top.NextAt
import UdpLayer.Top.PullSelect
import UdpLayer.Top.PullSettles

/-! # The datagram `prepare` answered

It is the one the chosen row sends next, and it can go (`RetainedReady`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type}

/-- `Ready`, with `Udp.sendable = ok true` for a datagram whose source is settled. -/
structure RetainedReady (mem : memory.Memory X M P R AD) (s1 : Udp X M P R AD) (n : Usize)
    (hd : fictionet_core.layer.Header Rd) : Prop where
  ready : Ready mem s1 n hd
  sendable : ∀ sock es met pay m, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows s1.chosen = ok (some sock) →
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay → es[sock.waiting.val]? = some m →
    (unspecOf m.entry && acquiringOf s1.bootstrap.mode) = false →
    Udp.sendable mem s1 m = ok true

/-- What native `prepare` at `now` on `s` did when it answered `header`: `s1` is
the state the sender selection left, and `s'.chosen` the row it chose. `ready` is
the native state `emit` and `unsent` start from. -/
structure UdpPreparedHead (mem : memory.Memory X M P R AD) (n : Usize)
    (s s1 s' : Udp X M P R AD) (now : U64)
    (header : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) : Prop where
  noError : s.send_error = none
  select : UdpSelectRun mem n s now s1 (some s'.chosen)
  state : s' = { s1 with chosen := s'.chosen }
  small : header.len.val ≤ Udp.maxLength
  ready : RetainedReady mem s' n header

theorem udp_prepare_head_of_run {mem : memory.Memory X M P R AD}
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n : Usize} {s s' : Udp X M P R AD} {now : U64} {boot : Bootstrap}
    {header : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) (mode : mem.BOOTSTRAP = ok boot)
    (bootstrap : s.bootstrap.mode = boot)
    (queues : ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      ∃ es met, ∃ pay : Slice U8, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧ ∀ m ∈ es, LengthAllowed m.remote m.len)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (some header, s')) :
    ∃ s1, UdpPreparedHead mem n s s1 s' now header := by
  cases prepares_of_prepare mem run with
  | @ready i len m s1 initializing source requested noError turn first can unspecified from_ total asked =>
  have sel := udp_select_of_turn laws count turn
  obtain ⟨lt, _⟩ := sel.chosen i rfl
  obtain ⟨sock, read, place⟩ := udp_first_is_next first
  obtain ⟨es, met, pay, view, allowed⟩ : ∃ es met, ∃ pay : Slice U8,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx es met pay ∧ ∀ m ∈ es, LengthAllowed m.remote m.len := by
    obtain ⟨o, _, acc⟩ := laws.law.agree s.rows i
    cases o with
    | none => rw [(sel.rows i lt).1 acc.row] at read; cases Library.ok_inj read
    | some s0 =>
      obtain ⟨d, kept⟩ := (sel.rows i lt).2 s0 acc.row
      obtain rfl := Option.some.inj (Library.ok_inj (kept.symm.trans read))
      exact queues i s0 lt acc.row
  have frame := sel.frame
  unfold UdpPullFrame at frame
  have bootstrap1 : s1.bootstrap.mode = boot := by rw [frame]; exact bootstrap
  have marked := unspecified_source_spec mem boot m s1.bootstrap bootstrap1
  rw [UdpLayerMemory.with_boot mem mode] at marked
  replace allowed := allowed m (List.mem_of_getElem? (place view))
  obtain ⟨goes, sendable⟩ : GoesFrom mem s1 n m source initializing ∧
      ((unspecOf m.entry && acquiringOf boot) = false → Udp.sendable mem s1 m = ok true) := by
    cases can with
    | acquiring source' asked' =>
      obtain rfl := Library.ok_inj (source'.symm.trans unspecified)
      obtain rfl := Library.ok_inj from_
      obtain ⟨_, judged, iff_⟩ := boots_spec mem boot s1 bootstrap1 m n sel.count fun j =>
        let ⟨o, _, acc⟩ := laws.law.agree s1.rows j; ⟨o, acc.row⟩
      rw [UdpLayerMemory.with_boot mem mode] at judged
      obtain ⟨isBoot, held⟩ := iff_.mp (Library.ok_inj (judged.symm.trans asked'))
      obtain ⟨isBoot, acquiring⟩ := (Bool.and_eq_true _ _).mp isBoot
      have is_ : boot = .Acquiring := by cases boot <;> simp [acquiringOf] at acquiring ⊢
      refine ⟨.inr ⟨rfl, rfl, isBoot, is_ ▸ mode, held⟩, fun no => ?_⟩
      cases Library.ok_inj ((marked.symm.trans source').trans rfl) ▸ no
    | sourced source' asked' =>
      obtain rfl := Library.ok_inj (source'.symm.trans unspecified)
      refine ⟨.inl ⟨rfl, fun b is_ => ?_, from_⟩, fun _ => asked'⟩
      obtain rfl := Library.ok_inj (mode.symm.trans is_)
      exact Library.ok_inj (marked.symm.trans source')
  refine ⟨s1, noError, sel, rfl, allowed.whole total,
    ⟨by change s1.send_error = _; rw [frame]; exact noError, i, sock, es, met, pay, m, source, initializing, rfl, lt, read,
      view, place view, allowed, total, asked, rfl, goes⟩, ?_⟩
  intro sock2 es2 met2 pay2 m2 read2 view2 place2 plain
  obtain rfl := Option.some.inj (Library.ok_inj (read2.symm.trans read))
  obtain ⟨rfl, _, _⟩ := view_det view2 view
  obtain rfl := Option.some.inj (place2.symm.trans (place view))
  exact sendable (by rw [← bootstrap1]; exact plain)

/-- The chosen row sends a datagram next. -/
theorem RetainedReady.sends {mem : memory.Memory X M P R AD} {n : Usize} {s : Udp X M P R AD}
    {unit : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} (ready : RetainedReady mem s n unit) :
    s.chosen.val < n.val ∧ ∃ k, UdpSendsAt mem s s.chosen k :=
  let ⟨_, _, _, _, _, _, _, _, _, chosen, inside, read, view, place, _⟩ := ready.ready
  ⟨chosen ▸ inside, _, _, _, _, _, _, ⟨chosen ▸ read, view, place⟩, rfl⟩

theorem RetainedReady.queued {mem : memory.Memory X M P R AD} {n : Usize} {s : Udp X M P R AD}
    {unit : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} (ready : RetainedReady mem s n unit) :
    QueuedAt mem s.rows n s.chosen :=
  let ⟨inside, _, sends⟩ := ready.sends; sends.queued inside

/-- The fields of the SEND that no entry chooses. -/
theorem RetainedReady.request {mem : memory.Memory X M P R AD} {n : Usize}
    {s : Udp X M P R AD} {unit : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (ready : RetainedReady mem s n unit) : unit.len.val ≤ Udp.maxLength ∧
      unit.requested.payload.val = unit.len.val ∧ unit.requested.receiver_limit = none := by
  obtain ⟨_, _, _, _, _, _, m, source, initializing, _, _, _, _, _, allowed, total, request, _⟩ := ready.ready
  have small := allowed.whole total
  have exact_ : ∀ i, fictionet_interface_datagrams.length unit.len = ok i → i.val = unit.len.val := by
    intro i run
    have bound := small
    unfold Udp.maxLength at bound
    unfold fictionet_interface_datagrams.length at run
    have top : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = 4294967295 := by
      rw [UScalar.cast_val_eq]
      have max : core.num.U32.MAX.val = 4294967295 := rfl
      rw [max, Nat.mod_eq_of_lt (by scalar_tac)]
    have within : ¬ unit.len > UScalar.cast .Usize core.num.U32.MAX := by
      change ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < unit.len.val
      omega
    simp only [lift, Std.bind_ok, within, ↓reduceIte] at run
    rw [← Library.ok_inj run, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change unit.len.val < 2 ^ 32; omega)
  unfold send_of at request
  cases entry : m.entry with
  | Outbound _ _ _ _ _ _ | Datagram _ _ _ =>
    rw [entry] at request
    obtain ⟨i, length, request⟩ := Library.bind_ok_inv request
    rw [← Library.ok_inj request]; exact ⟨small, exact_ i length, rfl⟩

end UdpLayerTop
