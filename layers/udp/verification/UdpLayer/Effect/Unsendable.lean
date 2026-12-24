import FictionetLayerUdp
import UdpLayer.Effect.First
import UdpLayer.Effect.FirstCopy
import UdpLayer.Effect.Refuse
import Library

/-! # Effect of `Udp::unsendable`

What `unsendable` reads of the first datagram queued on the socket at `at`
(`Verdict`), and what it then does: defers the socket while the datagram's
source waits for an address (`deferred`), or drops a datagram whose source the
host does not hold (`Dropped`), checks the socket's sources again (`Rechecked`)
and answers `Nothing`, or reports the drop: the socket `at`, whose first
datagram it was, the datagram's destination, and `SourceNotLocal` or
`DoesNotFit` (`answerOf`). With no datagram queued it does nothing. The only
proof that unfolds `Udp.unsendable`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Whether the datagram names a source: a local address that is not zero, of
its destination's family. -/
def namedOf (m : Meta) : Bool :=
  match m.local, m.remote with
  | .V4 a, .V4 _ => !decide (core.num.U32.from_be_bytes a = 0#u32)
  | .V6 a, .V6 _ => !decide (core.num.U128.from_be_bytes a = 0#u128)
  | _, _ => false

/-- What `unsendable` reads of the datagram's addresses is `namedOf`. -/
theorem named_reads (m : Meta) : ∃ family zero, same_family m.local m.remote = ok family ∧
    unspecified m.local = ok zero ∧ (family && !zero) = namedOf m := by
  unfold namedOf same_family unspecified
  rcases m.local with a | a <;> rcases m.remote with b | b <;> simp [lift]

/-- What `unsendable` reads of `m`, the first datagram on the socket at `at`:
whether its source is held, whether it waits for an address, and whether it
fits and names a source or was queued under the bootstrap permission
(`notLocal`). -/
inductive Verdict (s : Udp X M P R AD) (at_ : Usize) (m : Meta) : Bool → Bool → Bool → Prop
  /-- The datagram goes from the unspecified address; `fits` is whether it fits. -/
  | unspecified {fits : Bool}
      (first : Udp.first_copy mem s at_ = ok (some m))
      (unspec : unspecified_source mem m s.bootstrap = ok true)
      (fit : fits_family m.remote m.len s.size4_max s.size6_max = ok fits) :
      Verdict s at_ m false false fits
  /-- The datagram names a source: whether the host holds it, and whether it
  waits for an address. -/
  | specified {held waits fits : Bool}
      (first : Udp.first_copy mem s at_ = ok (some m))
      (unspec : unspecified_source mem m s.bootstrap = ok false)
      (hheld : Udp.held_source mem s m = ok held)
      (hwaits : Udp.awaits_source mem s m = ok waits)
      (fit : fits_family m.remote m.len s.size4_max s.size6_max = ok fits) :
      Verdict s at_ m held waits (fits && namedOf m)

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

/-- What `unsendable` answers of the datagram `m`, first on the socket `at_`,
once the socket's sources are checked again: nothing when its source is held,
else that it was dropped, with why and its destination. -/
def answerOf (at_ : Usize) (m : Meta) (held notLocal : Bool) :
    fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage) :=
  if held then .Nothing
  else .Up (.Unsent at_ (if notLocal then .SourceNotLocal else .DoesNotFit) m.remote)

/-- The runs of `unsendable`. -/
inductive UnsendableRun (s : Udp X M P R AD) (at_ : Usize) (now : U64) :
    fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage) → Udp X M P R AD → Prop
  /-- No datagram is queued there. -/
  | empty (first : Udp.first_copy mem s at_ = ok none) : UnsendableRun s at_ now .Nothing s
  /-- The datagram's source waits for an address: the socket is deferred. -/
  | deferred {m : Meta} {held notLocal : Bool} {s' : Udp X M P R AD}
      (verdict : Verdict mem s at_ m held true notLocal)
      (deferChosen : Udp.deferred_chosen mem { s with chosen := at_ } now = ok s') :
      UnsendableRun s at_ now .Nothing s'
  /-- Otherwise the datagram is dropped unless its source is held, and the
  socket's sources are checked again. -/
  | checked {m : Meta} {held notLocal : Bool} {s2 : Udp X M P R AD} {t : R}
      (verdict : Verdict mem s at_ m held false notLocal)
      (drop : Dropped mem s at_ held s2)
      (recheck : Rechecked mem s2 at_ t) :
      UnsendableRun s at_ now (answerOf at_ m held notLocal) { s2 with rows := t }

/-- A run gives `unsendable`'s answer. -/
theorem unsendable_of_run {s s' : Udp X M P R AD} {at_ : Usize} {now : U64}
    {r : fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)}
    (h : UnsendableRun mem s at_ now r s') : Udp.unsendable mem s at_ now = ok (r, s') := by
  cases h with
  | empty first => unfold Udp.unsendable; simp [first]
  | @deferred m _ _ _ verdict defer =>
    unfold Udp.unsendable
    cases verdict with
    | specified first unspec hheld hwaits fit =>
      rename_i fits
      obtain ⟨family, zero, hfamily, hzero, -⟩ := named_reads m
      simp [first, unspec, fit, hfamily, hzero, hheld, hwaits, defer]
  | @checked m _ notLocal _ _ verdict drop recheck =>
    unfold Udp.unsendable
    cases verdict with
    | unspecified first unspec fit =>
      cases drop
      cases recheck <;> cases notLocal <;> simp [*, answerOf]
    | specified first unspec hheld hwaits fit =>
      rename_i fits
      obtain ⟨family, zero, hfamily, hzero, hnamed⟩ := named_reads m
      rw [← hnamed]
      cases drop <;> cases recheck <;> cases fits <;> cases family <;> cases zero <;>
        simp [*, answerOf]

/-- `unsendable`'s answer is one of its runs. -/
theorem unsendable_to_run {s s' : Udp X M P R AD} {at_ : Usize} {now : U64}
    {r : fictionet_core.layer.Pulled (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)}
    (h : Udp.unsendable mem s at_ now = ok (r, s')) : UnsendableRun mem s at_ now r s' := by
  unfold Udp.unsendable at h
  obtain ⟨o, hf, h⟩ := Library.bind_ok_inv h
  rcases o with _ | m
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .empty hf
  obtain ⟨fits, hfit, h⟩ := Library.bind_ok_inv h
  obtain ⟨b, hu, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨held, waits, notLocal⟩, hread, h⟩ := Library.bind_ok_inv h
  have hv : Verdict mem s at_ m held waits notLocal := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hread
      obtain ⟨family, zero, hfamily, hzero, hnamed⟩ := named_reads m
      rw [hfamily, Std.bind_ok, hzero, Std.bind_ok] at hread
      obtain ⟨held', hh, hread⟩ := Library.bind_ok_inv hread
      obtain ⟨waits', hw, hread⟩ := Library.bind_ok_inv hread
      have same := Library.ok_inj hread
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      rw [show (decide ¬zero = true) = !zero by cases zero <;> rfl, hnamed]
      exact .specified hf hu hh hw hfit
    · simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hread
      obtain ⟨rfl, rfl, rfl⟩ := hread
      exact .unspecified hf hu hfit
  simp only [Std.uncurry_apply_pair] at h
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
    obtain ⟨rfl, rfl⟩ : r = answerOf at_ m held notLocal ∧ s' = { s2 with rows := t } := by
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
    s.send_error, s.send_error_at, s.ephemeral_key, s.ephemeral_binds, s.deferred_at, s.bootstrap, s.too_big, s.config)

private abbrev queueLoop (s : Udp X M P R AD) (count at_ : Usize) :=
  Udp.queue_failed_v6_loop mem s.rows s.turn s.chosen s.source4 s.source6 s.addresses
    s.size4_max s.size6_max s.send_error s.send_error_at s.ephemeral_key s.ephemeral_binds
    s.deferred_at s.bootstrap s.too_big s.config count at_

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
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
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
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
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
      key, binds, deferred, bootstrap, tooBig, config⟩ := values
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

/-- What `queue_failed_v6` does, whatever the row count. -/
theorem queue_failed_v6_run {s s' : Udp X M P R AD} (run : Udp.queue_failed_v6 mem s = ok s') :
    ∃ count, QueueFailedResolution mem s count s' := by
  have whole := run
  unfold Udp.queue_failed_v6 at run
  dsimp only at run
  split at run
  · obtain rfl := Library.ok_inj run
    exact ⟨0#usize, .unchanged⟩
  · obtain ⟨count, size, _⟩ := Library.bind_ok_inv run
    exact ⟨count, queue_failed_resolution_effect mem s s' count size whole⟩

private theorem refuse_sources {u u' : Udp X M P R AD} {v4 : U32} {v6 : U128} {addrs : AD} {at_ : Usize}
    (run : Udp.refuse mem { u with source4 := v4, source6 := v6, addresses := addrs } at_ = ok u') :
    ∃ old, Udp.refuse mem u at_ = ok old ∧
      u' = { old with source4 := v4, source6 := v6, addresses := addrs } := by
  cases (refuse_effect mem _ at_ u').mp run with
  | absent write => exact ⟨_, (refuse_effect mem u at_ _).mpr (.absent write), rfl⟩
  | popped write pop => exact ⟨_, (refuse_effect mem u at_ _).mpr (.popped write pop), rfl⟩

private theorem queueLoop_sources (s : Udp X M P R AD) (count : Usize) (v4 : U32) (v6 : U128) (addrs : AD) :
    ∀ (remaining : Nat) (at_ : Usize) (out), count.val - at_.val = remaining →
      queueLoop mem { s with source4 := v4, source6 := v6, addresses := addrs } count at_ = ok out →
      ∃ old : Udp X M P R AD, queueLoop mem s count at_ = ok (queueFields old) ∧
        out = queueFields ({ old with source4 := v4, source6 := v6, addresses := addrs } : Udp X M P R AD) := by
  intro remaining
  induction remaining with
  | zero =>
    intro at_ out exhausted run
    have stop : ¬ at_ < count := by scalar_tac
    unfold queueLoop at run ⊢
    rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_right stop] at run
    rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_right stop]
    exact ⟨s, rfl, (Library.ok_inj run).symm⟩
  | succ remaining ih =>
    intro at_ out left run
    have inside : at_ < count := by scalar_tac
    have next : ∀ j, at_ + 1#usize = ok j → count.val - j.val = remaining := by
      intro j added
      obtain ⟨index, call, value⟩ := Library.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [call, Result.ok.injEq] at added
      subst j
      scalar_tac
    unfold queueLoop at run ⊢
    rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_left inside] at run
    rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_left inside]
    obtain ⟨row, read, run⟩ := Library.bind_ok_inv run
    replace read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok row := read
    rw [read, Std.bind_ok]
    cases row with
    | none =>
      obtain ⟨j, added, tail⟩ := Library.bind_ok_inv run
      simp only [added, Std.bind_ok]
      exact ih j out (next j added) tail
    | some sock =>
      cases failed : sock.wait_v6 with
      | None | Resolving _ =>
        simp only [failed, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run ⊢
        obtain ⟨j, added, tail⟩ := Library.bind_ok_inv run
        simp only [added, Std.bind_ok]
        exact ih j out (next j added) tail
      | Failed =>
        simp only [failed, Std.bind_ok, ↓reduceIte] at run ⊢
        by_cases empty : sock.tx.len = 0#usize
        · simp only [empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run ⊢
          obtain ⟨j, added, tail⟩ := Library.bind_ok_inv run
          simp only [added, Std.bind_ok]
          exact ih j out (next j added) tail
        · have found : (sock.tx.len != 0#usize) = true := bne_iff_ne.mpr empty
          simp only [found, ↓reduceIte] at run ⊢
          obtain ⟨popped, drop, run⟩ := Library.bind_ok_inv run
          obtain ⟨old, dropOld, rfl⟩ := refuse_sources mem (u := s) drop
          refine ⟨{ old with send_error := some .AddressUnreachable6, send_error_at := at_ }, ?_,
            (Library.ok_inj run).symm⟩
          show Std.bind (Udp.refuse mem s at_) _ = _
          rw [dropOld, Std.bind_ok]

/-- `queue_failed_v6` does not read the sources or the addresses: it does the same whatever they are. -/
theorem udp_queue_failed_v6_sources_commute {u u' : Udp X M P R AD} {v4 : U32} {v6 : U128} {addrs : AD}
    (noErr : u.send_error = none)
    (run : Udp.queue_failed_v6 mem { u with source4 := v4, source6 := v6, addresses := addrs } = ok u') :
    ∃ uOld, Udp.queue_failed_v6 mem u = ok uOld ∧
      u' = { uOld with source4 := v4, source6 := v6, addresses := addrs } := by
  unfold Udp.queue_failed_v6 at run ⊢
  have free : core.option.Option.is_some u.send_error = false := by rw [noErr]; rfl
  simp only [free, Bool.false_eq_true, ↓reduceIte] at run ⊢
  obtain ⟨count, size, run⟩ := Library.bind_ok_inv run
  obtain ⟨values, loop, result⟩ := Library.bind_ok_inv run
  obtain ⟨old, plain, rfl⟩ := queueLoop_sources mem u count v4 v6 addrs count.val 0#usize values (by simp) loop
  unfold queueLoop at plain
  exact ⟨old, by simp only [size, plain, Std.bind_ok, Std.uncurry_apply_pair], (Library.ok_inj result).symm⟩

end UdpLayerSim
