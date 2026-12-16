import FictionetLayerUdp
import UdpLayer.Effect.First
import UdpLayer.Effect.FirstCopy
import Library

/-! # Effect of `Udp::unsendable`

What `unsendable` reads of the first datagram queued on the socket at `at`
(`Verdict`), and what it then does: defers the socket while the datagram's
source waits for an address (`deferred`), or drops a datagram whose source the
host does not hold (`Dropped`), checks the socket's sources again (`Rechecked`)
and answers `Nothing`, or the refusal `SourceNotLocal` or `DoesNotFit`
(`answerOf`). The only proof that unfolds `Udp.unsendable`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

def withdrawnOf : Entry → Bool
  | .Outbound _ .Withdrawn _ _ _ => true
  | _ => false

/-- What `unsendable` reads of the first datagram on the socket at `at`:
whether its source is held, whether it waits for an address, and whether it
fits after source withdrawal or bootstrap revocation (`notLocal`). -/
inductive Verdict (s : Udp X M P R AD) (at_ : Usize) : Bool → Bool → Bool → Prop
  /-- No datagram is queued there. -/
  | empty (first : Udp.first_copy mem s at_ = ok none) : Verdict s at_ false false false
  /-- The datagram goes from the unspecified address; `fits` is whether it fits. -/
  | unspecified {m : Meta} {fits : Bool}
      (first : Udp.first_copy mem s at_ = ok (some m))
      (unspec : unspecified_source mem m s.bootstrap = ok true)
      (fit : fits_family m.remote m.len s.size4_max s.size6_max = ok fits) :
      Verdict s at_ false false fits
  /-- The datagram names a source: whether the host holds it, and whether it
  waits for an address. -/
  | specified {m : Meta} {held waits fits : Bool}
      (first : Udp.first_copy mem s at_ = ok (some m))
      (unspec : unspecified_source mem m s.bootstrap = ok false)
      (hheld : Udp.held_source mem s m = ok held)
      (hwaits : Udp.awaits_source mem s m = ok waits)
      (fit : fits_family m.remote m.len s.size4_max s.size6_max = ok fits) :
      Verdict s at_ held waits (fits && withdrawnOf m.entry)

/-- The layer after the datagram is dropped, or kept when its source is held. -/
inductive Dropped (s : Udp X M P R AD) (at_ : Usize) : Bool → Udp X M P R AD → Prop
  | kept : Dropped s at_ true s
  | dropped {s2 : Udp X M P R AD} (refuse : Udp.refuse mem s at_ = ok s2) : Dropped s at_ false s2

/-- The rows after the socket at `at` checks its sources again. -/
inductive Rechecked (s : Udp X M P R AD) (at_ : Usize) : R → Prop
  | none {back : Option (Socket M P) → R}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (none, back)) :
      Rechecked s at_ (back none)
  | some {back : Option (Socket M P) → R} {sk sk' : Socket M P}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (some sk, back))
      (check : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sk s.source4 s.source6
        s.addresses = ok sk') :
      Rechecked s at_ (back (some sk'))

/-- What `unsendable` answers once the socket's sources are checked again. -/
def answerOf (held notLocal : Bool) :
    fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage) :=
  if held then .Nothing
  else if notLocal then .Up (.Sent (.Refused .SourceNotLocal))
  else .Up (.Sent (.Refused .DoesNotFit))

/-- What `unsendable` reads of the first datagram on the socket at `at`, by
name: the verdict, and the state it carries on with. -/
structure ReadOf (s : Udp X M P R AD) (at_ : Usize) (x : Udp X M P R AD × Bool × Bool × Bool)
    (held waits notLocal : Bool) : Prop where
  /-- The verdict on the datagram. -/
  verdict : Verdict mem s at_ held waits notLocal
  /-- The state and the verdict's answers. -/
  carried : x = (s, held, waits, notLocal)

/-- The runs of `unsendable`. -/
inductive UnsendableRun (s : Udp X M P R AD) (at_ : Usize) (now : U64) :
    fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage) → Udp X M P R AD → Prop
  /-- The datagram's source waits for an address: the socket is deferred. -/
  | deferred {held notLocal : Bool} {s' : Udp X M P R AD}
      (verdict : Verdict mem s at_ held true notLocal)
      (deferChosen : Udp.deferred_chosen mem { s with chosen := at_ } now = ok s') :
      UnsendableRun s at_ now .Nothing s'
  /-- Otherwise the datagram is dropped unless its source is held, and the
  socket's sources are checked again. -/
  | checked {held notLocal : Bool} {s2 : Udp X M P R AD} {t : R}
      (verdict : Verdict mem s at_ held false notLocal)
      (drop : Dropped mem s at_ held s2)
      (recheck : Rechecked mem s2 at_ t) :
      UnsendableRun s at_ now (answerOf held notLocal) { s2 with rows := t }

/-- A run gives `unsendable`'s answer. -/
theorem unsendable_of_run {s s' : Udp X M P R AD} {at_ : Usize} {now : U64}
    {r : fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)}
    (h : UnsendableRun mem s at_ now r s') : Udp.unsendable mem s at_ now = ok (r, s') := by
  cases h with
  | deferred verdict defer =>
    unfold Udp.unsendable
    cases verdict with
    | specified first unspec hheld hwaits fit =>
      rename_i m fits
      cases he : m.entry with
      | Outbound _ sc _ _ _ =>
        cases sc <;> simp [first, unspec, fit, he] <;> rw [← he] <;>
          simp [hheld, hwaits, defer]
      | Datagram =>
        simp [first, unspec, fit, he]
        rw [← he]
        simp [hheld, hwaits, defer]
  | checked verdict drop recheck =>
    unfold Udp.unsendable
    cases verdict with
    | empty first =>
      cases drop
      cases recheck <;> simp [*, answerOf]
    | unspecified first unspec fit =>
      cases drop
      cases recheck <;> simp [*, answerOf] <;> split <;> rfl
    | specified first unspec hheld hwaits fit =>
      rename_i m fits
      cases he : m.entry with
      | Outbound _ sc _ _ _ =>
        cases sc <;> simp [first, unspec, fit, he, withdrawnOf] <;> rw [← he] <;>
          cases drop <;> cases recheck <;> simp [*, -he, answerOf] <;> split <;> rfl
      | Datagram =>
        simp [first, unspec, fit, he, withdrawnOf]
        rw [← he]
        cases drop <;> cases recheck <;> simp [*, -he, answerOf]

/-- `unsendable`'s answer is one of its runs. -/
theorem unsendable_to_run {s s' : Udp X M P R AD} {at_ : Usize} {now : U64}
    {r : fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)}
    (h : Udp.unsendable mem s at_ now = ok (r, s')) : UnsendableRun mem s at_ now r s' := by
  unfold Udp.unsendable at h
  obtain ⟨o, hf, h⟩ := Library.bind_ok_inv h
  obtain ⟨x, hx, h⟩ := Library.bind_ok_inv h
  obtain ⟨held, waits, notLocal, hread⟩ : ∃ held waits notLocal,
      ReadOf mem s at_ x held waits notLocal := by
    rcases o with _ | m
    · simp only [Result.ok.injEq] at hx
      exact ⟨_, _, _, { verdict := .empty hf, carried := hx.symm }⟩
    · obtain ⟨fits, hfit, hx⟩ := Library.bind_ok_inv hx
      obtain ⟨b, hu, hx⟩ := Library.bind_ok_inv hx
      obtain ⟨y, hy, hx⟩ := Library.bind_ok_inv hx
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hy
        have hRead : (do
            let held ← Udp.held_source mem s m
            let waits ← Udp.awaits_source mem s m
            ok (held, waits, fits && withdrawnOf m.entry)) = ok y := by
          cases he : m.entry with
          | Outbound _ sc _ _ _ =>
            cases sc <;> simp [he, withdrawnOf] at hy ⊢ <;> simpa only [← he] using hy
          | Datagram =>
            simp [he, withdrawnOf] at hy ⊢
            simpa only [← he] using hy
        obtain ⟨held, hh, hRead⟩ := Library.bind_ok_inv hRead
        obtain ⟨waits, hw, hRead⟩ := Library.bind_ok_inv hRead
        have hy := Library.ok_inj hRead
        subst y
        exact ⟨_, _, _, ⟨.specified hf hu hh hw hfit, by simpa using hx.symm⟩⟩
      · simp only [↓reduceIte, Result.ok.injEq] at hy
        subst hy
        exact ⟨_, _, _, ⟨.unspecified hf hu hfit, by simpa using hx.symm⟩⟩
  have hv := hread.verdict
  obtain rfl := hread.carried
  simp at h
  cases waits
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
    have hdrop : Dropped mem s at_ held s2 := by
      cases held
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs2
        exact .dropped hs2
      · simp only [↓reduceIte, Result.ok.injEq] at hs2
        subst hs2
        exact .kept
    obtain ⟨⟨o1, back⟩, hrm, h⟩ := Library.bind_ok_inv h
    simp at h
    obtain ⟨t, ht, h⟩ := Library.bind_ok_inv h
    have hre : Rechecked mem s2 at_ t := by
      rcases o1 with _ | sk
      · simp only [Result.ok.injEq] at ht
        subst ht
        exact .none hrm
      · obtain ⟨sk', hck, ht⟩ := Library.bind_ok_inv ht
        simp only [Result.ok.injEq] at ht
        subst ht
        exact .some hrm hck
    obtain ⟨rfl, rfl⟩ : r = answerOf held notLocal ∧ s' = { s2 with rows := t } := by
      cases held <;> cases notLocal <;>
        simp only [answerOf, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h ⊢ <;>
        exact ⟨h.1.symm, h.2.symm⟩
    exact .checked hv hdrop hre
  · simp only [↓reduceIte] at h
    obtain ⟨s2, hd, h⟩ := Library.bind_ok_inv h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .deferred hv hd

/-- The runs of `unsendable` are its answers. -/
theorem unsendable_effect (s s' : Udp X M P R AD) (at_ : Usize) (now : U64)
    (r : fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)) :
    Udp.unsendable mem s at_ now = ok (r, s') ↔ UnsendableRun mem s at_ now r s' :=
  ⟨unsendable_to_run mem, unsendable_of_run mem⟩

/-- A failure uses the report slot only after dropping the head of a failed socket. -/
inductive QueueFailedResolution (s : Udp X M P R AD) (count : Usize) : Udp X M P R AD → Prop
  | unchanged : QueueFailedResolution s count s
  | queued {at_ : Usize} {sock : Socket M P} {popped : Udp X M P R AD}
      (within : at_.val < count.val)
      (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock))
      (failed : sock.wait_v6 = .Failed)
      (nonempty : sock.tx.len ≠ 0#usize)
      (drop : Udp.refuse mem s at_ = ok popped) :
      QueueFailedResolution s count
        { popped with send_error := some .AddressUnreachable6, send_error_at := at_ }

private abbrev queueFields (s : Udp X M P R AD) :=
  (s.rows, s.turn, s.chosen, s.source4, s.source6, s.addresses, s.size4_max, s.size6_max,
    s.send_error, s.send_error_at, s.ephemeral_key, s.ephemeral_binds, s.deferred_at, s.bootstrap, s.too_big)

private abbrev queueLoop (s : Udp X M P R AD) (count at_ : Usize) :=
  Udp.queue_failed_v6_loop mem s.rows s.turn s.chosen s.source4 s.source6 s.addresses
    s.size4_max s.size6_max s.send_error s.send_error_at s.ephemeral_key s.ephemeral_binds
    s.deferred_at s.bootstrap s.too_big count at_

private theorem queueLoop_effect (s : Udp X M P R AD) (count : Usize) :
    ∀ (remaining : Nat) (at_ : Usize) (s' : Udp X M P R AD),
      count.val - at_.val = remaining →
      queueLoop mem s count at_ = ok (queueFields s') →
      QueueFailedResolution mem s count s' ∧
      (s'.send_error = none → ∀ i sock, at_.val ≤ i.val → i.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some sock) →
        sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed) := by
  intro remaining
  induction remaining with
  | zero =>
    intro at_ s' exhausted run
    have stop : ¬ at_ < count := by scalar_tac
    unfold queueLoop at run
    rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_right stop] at run
    have same := Library.ok_inj run
    cases s
    cases s'
    simp only [queueFields, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
    exact ⟨.unchanged, fun _ i _ lower upper _ _ => False.elim (by omega)⟩
  | succ remaining ih =>
    intro at_ s' left run
    have inside : at_ < count := by scalar_tac
    have next : ∀ j, at_ + 1#usize = ok j → count.val - j.val = remaining := by
      intro j added
      obtain ⟨index, call, value⟩ := Library.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [call, Result.ok.injEq] at added
      subst j
      scalar_tac
    have nextValue : ∀ j, at_ + 1#usize = ok j → j.val = at_.val + 1 := by
      intro j added
      obtain ⟨index, call, value⟩ := Library.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      obtain rfl := Library.ok_inj (added.symm.trans call)
      exact value
    have extend : ∀ j, at_ + 1#usize = ok j →
        QueueFailedResolution mem s count s' →
        (s'.send_error = none → ∀ i sock, j.val ≤ i.val → i.val < count.val →
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some sock) →
          sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed) →
        (∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock) →
          sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed) →
        (s'.send_error = none → ∀ i sock, at_.val ≤ i.val → i.val < count.val →
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some sock) →
          sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed) := by
      intro j added effect rest checked empty i sock lower upper read nonempty
      cases effect with
      | unchanged =>
        by_cases first : i = at_
        · subst i
          exact checked sock read nonempty
        · have bigger : j.val ≤ i.val := by
            have distinct : i.val ≠ at_.val := fun eq => first (UScalar.eq_of_val_eq eq)
            rw [nextValue j added]
            omega
          exact rest empty i sock bigger upper read nonempty
      | queued _ _ _ _ _ => cases empty
    unfold queueLoop at run
    rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_left inside] at run
    obtain ⟨row, read, run⟩ := Library.bind_ok_inv run
    cases row with
    | none =>
      obtain ⟨j, added, tail⟩ := Library.bind_ok_inv run
      obtain ⟨effect, rest⟩ := ih j s' (next j added) tail
      refine ⟨effect, extend j added effect rest ?_⟩
      intro sock actual _
      rw [read] at actual
      cases Library.ok_inj actual
    | some sock =>
      cases failed : sock.wait_v6 with
      | None | Resolving _ =>
        simp only [failed, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨j, added, tail⟩ := Library.bind_ok_inv run
        obtain ⟨effect, rest⟩ := ih j s' (next j added) tail
        refine ⟨effect, extend j added effect rest ?_⟩
        intro actualSock actual _
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans actual))
        rw [failed]
        intro impossible
        cases impossible
      | Failed =>
        simp only [failed, Std.bind_ok, ↓reduceIte] at run
        by_cases empty : sock.tx.len = 0#usize
        · simp only [empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
          obtain ⟨j, added, tail⟩ := Library.bind_ok_inv run
          obtain ⟨effect, rest⟩ := ih j s' (next j added) tail
          refine ⟨effect, extend j added effect rest ?_⟩
          intro actualSock actual nonempty
          obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans actual))
          exact (nonempty empty).elim
        · have found : (sock.tx.len != 0#usize) = true := bne_iff_ne.mpr empty
          simp only [found, ↓reduceIte] at run
          obtain ⟨popped, drop, run⟩ := Library.bind_ok_inv run
          have same : queueFields ({ popped with
              send_error := some .AddressUnreachable6
              send_error_at := at_ } : Udp X M P R AD) = queueFields s' := Library.ok_inj run
          cases popped
          cases s'
          simp only [queueFields, Prod.mk.injEq] at same
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
          exact ⟨.queued inside read failed empty drop, fun impossible => by cases impossible⟩

theorem queue_failed_resolution_readback (s s' : Udp X M P R AD) (count : Usize)
    (size : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count)
    (run : Udp.queue_failed_v6 mem s = ok s') :
    QueueFailedResolution mem s count s' ∧
      (s'.send_error = none → ∀ i sock, i.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some sock) →
        sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed) := by
  unfold Udp.queue_failed_v6 at run
  dsimp only at run
  split at run
  · rename_i occupied
    obtain rfl := Library.ok_inj run
    refine ⟨.unchanged, ?_⟩
    intro empty
    simp [empty, core.option.Option.is_some] at occupied
  · rw [size, Std.bind_ok] at run
    obtain ⟨values, loop, result⟩ := Library.bind_ok_inv run
    obtain ⟨rows, turn, chosen, source4, source6, addresses, size4, size6, error, handle,
      key, binds, deferred, bootstrap, tooBig⟩ := values
    simp only [Std.uncurry_apply_pair] at result
    have assembled := Library.ok_inj result
    have readback : queueLoop mem s count 0#usize = ok (queueFields s') := by
      rw [← assembled]
      exact loop
    obtain ⟨effect, suffix⟩ := queueLoop_effect mem s count count.val 0#usize s' (by simp) readback
    exact ⟨effect, fun empty i sock inside read nonempty =>
      suffix empty i sock (by simp) inside read nonempty⟩

theorem queue_failed_resolution_effect (s s' : Udp X M P R AD) (count : Usize)
    (size : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count)
    (run : Udp.queue_failed_v6 mem s = ok s') :
    QueueFailedResolution mem s count s' :=
  (queue_failed_resolution_readback mem s s' count size run).1

/-- A single-row pull leaves a sendable head untouched if no refusal or
deferral needs processing. The facade can omit the mutable view in this case. -/
theorem pull_sendable_single (s : Udp X M P R AD) (now : U64) (socket : Socket M P)
    (m : Meta)
    (single : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok 1#usize)
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows 0#usize = ok (some socket))
    (front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx = ok (some m))
    (noRefusal : s.send_error = none) (noDeferral : s.deferred_at = core.num.U64.MAX)
    (sendable : Udp.queued_is_sendable mem s m = ok true) :
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).pull s now = ok (.Nothing, s) := by
  have nonempty : socket.tx.len > 0#usize := by
    have notZero : socket.tx.len ≠ 0#usize := by
      intro zero
      simp [Queue.front, zero] at front
    scalar_tac
  have selected : Udp.next_sender mem s = ok (some 0#usize) := by
    have start : (if s.turn < 1#usize then ok s.turn else ok 0#usize) = ok 0#usize := by
      split
      · congr 1
        scalar_tac
      · rfl
    unfold Udp.next_sender
    simp only [single, bind_ok, start]
    rw [Udp.next_sender_loop, ite_eq_left (show (0#usize) < 1#usize by decide)]
    simp only [row, bind_ok, ite_eq_left nonempty]
  have head : Udp.first mem s 0#usize = ok (some m) :=
    (first_effect mem s 0#usize (some m)).2 (.socket row front)
  unfold Udp.queued_is_sendable at sendable
  obtain ⟨acquiring, source, sendable⟩ := Library.bind_ok_inv sendable
  cases acquiring
  · simp at sendable
    simp [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
      noRefusal, noDeferral, selected, head, source, sendable]
  · simp at sendable

/-- A pull returns the old IP refusal and refills the slot from the failed sockets. -/
theorem pull_ip_refusal_effect (s : Udp X M P R AD) (now : U64)
    {reason : fictionet_interface_datagrams.SendRefusal}
    (pending : s.send_error = some reason) (ipReport : s.send_error_at ≠ UNFIT) :
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).pull s now =
      (do
        let next ← Udp.queue_failed_v6 mem { s with send_error := none }
        ok (.Up (.IpResult (some s.send_error_at) (.Refused reason)), next)) := by
  simp [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
    pending, ipReport]

end UdpLayerSim
