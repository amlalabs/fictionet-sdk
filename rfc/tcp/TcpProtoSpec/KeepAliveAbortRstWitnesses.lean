import TcpProtoSpec.Endpoint

/-! # Witnesses for `AbortCloseOk` under `keepAliveAbortCfg`

Shows that:
- with the default canonical profile (`keepAliveAbortCfg = none`), `AbortCloseOk`
  rejects a keep-alive timeout abort even when probes go unanswered;
- with the native profile (`keepAliveAbortCfg = some ecfg`), `AbortCloseOk`
  allows a keep-alive timer abort triggered by `.keepAliveExpired` after at least
  two unanswered probes, keep-alives on, nothing outstanding, no user timeout in
  force, an RTO elapsed since the last probe, and an active `<SEQ=SND.NXT><CTL=RST>`
  sent in the same response;
- soft ICMP error reporting (`IcmpOk`), canonical retransmission timer expiry
  (`TimerManagedOk`), and keep-alive timer abort (`AbortCloseOk`) hold together
  when an independent `.keepAliveExpired` follows a soft ICMP report;
- with only one unanswered probe, after an answered probe resets the count,
  with a finite user timeout in force (`userTimeoutNow ≠ none`), without
  `.keepAliveExpired`, with an early deadline before `tk + RTO`, or with a
  non-active `<RST>` segment, `AbortCloseOk` rejects the abort deletion. -/

namespace TcpProtoSpec.KeepAliveAbortRstWitnesses

open TcpProtoSpec

private def lp : UInt16 := 12345
private def rp : UInt16 := 80
private def net : Network := .ipv4 0x0a000001#32 0x0a000002#32
private def agreed : Agreed := { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := false }

private def rtoStd : RtoProfile :=
  { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 1000, floor := 1000, cap := none }

private def ecfg : EndpointConfig where
  rto := rtoStd
  r1 := .count 3
  r2 := some (.elapsed 100000)
  r1Syn := .elapsed 3000
  r2Syn := some (.elapsed 180000)
  keepIdle := 2 * 60 * 60 * 1000
  keepAliveOctet := false
  pushFlags := false
  nagle := true
  diffserv := 0
  ttl := 64
  reports := true
  sendFraction := 1 / 2
  receiveFraction := 1 / 2
  overrideMs := 200
  probeBackoff := 2
  challengeLimit := 100
  challengeIntervalMs := 1000

private def sMore : SendMore :=
  { diffserv := 0, ttl := 64, sourceRoute := none, localAddress := .v4 0x0a000001#32 }

private def rMore : RecvMore :=
  { localAddress := .v4 0x0a000001#32, ipOptions := [] }

private def mkSeg (sp dp : UInt16) (seq ack : UInt32) (flags : Nat) : Segment :=
  { header :=
      { srcPort := sp, dstPort := dp, seq := seq, ack := ack,
        dataOffset := 5, reserved := 0, flags := Flags.ofNat flags,
        window := 65535, checksum := 0, urgent := 0 },
    options := [], data := [] }

private def mkTx (t : Nat) (seq ack : UInt32) (flags : Nat) : Tx :=
  { t := t, bytes := [], seg := mkSeg lp rp seq ack flags, ect := false,
    loc := { rcvWnd := 65535, ipOptionSize := 0, sndUp := none, held := fun _ => false } }

private def mkRx (t : Nat) (seq ack : UInt32) (flags : Nat) (rcvNxt : UInt32) : Rx :=
  { t := t, bytes := [], arrival := { segment := mkSeg rp lp seq ack flags },
    d := { rcvNxt := rcvNxt, rcvWnd := 65535, inWindow := true, tsVal := none,
           invalidate := false, verdict := .accept, action := .process,
           ceHonored := false, queued := [], rttSampleTicks := none } }

private def fSyn : Nat := 2
private def fRst : Nat := 4
private def fAck : Nat := 16
private def fSynAck : Nat := fSyn + fAck

private def estPrefix : List (Entry Unit) :=
  [.sent (mkTx 0 1000 0 fSyn) sMore,
   .received (mkRx 1 5000 1001 fSynAck 5001) rMore,
   .sent (mkTx 2 1001 5001 fAck) sMore]

private def kaProbe1 : Tx := mkTx 10002 1000 5001 fAck
private def kaProbe2 : Tx := mkTx 11002 1000 5001 fAck
private def kaAbortRst : Tx := mkTx 12002 1001 0 fRst
private def peerKaAck : Rx := mkRx 11500 5001 1001 fAck 5001

private def softIcmp : IcmpError Unit :=
  { control :=
      { ipv6 := false
        source := [10, 0, 0, 2]
        destination := [10, 0, 0, 1]
        hopLimit := 64
        fragmentHeader := false
        header := []
        specDest := none
        bytes := [3, 1, 0, 0, 0, 0, 0, 0] }
    protocol := 6
    originalHeader := [0x45, 0, 0, 40, 0, 0, 0x40, 0, 64, 6, 0, 0, 10, 0, 0, 1, 10, 0, 0, 2]
    quoted := [0x30, 0x39, 0, 80, 0, 0, 0x03, 0xe9]
    message := () }

private def kaAbortTail (t : Nat) : List (Entry Unit) :=
  [.keepAliveExpired t, .sent { kaAbortRst with t := t } sMore, .wire (.closed t .abort),
   .report t .aborted]

private def kaTwoProbesTr : List (Entry Unit) :=
  estPrefix ++ [.user 3 (.setKeepAlive true 10000), .sent kaProbe1 sMore, .sent kaProbe2 sMore] ++
    kaAbortTail 12002

private def kaSoftIcmpThenAbortTr : List (Entry Unit) :=
  estPrefix ++ [.user 3 (.setKeepAlive true 10000), .sent kaProbe1 sMore, .sent kaProbe2 sMore,
    .icmp 11500 softIcmp, .report 11500 (.icmp false 3 1)] ++ kaAbortTail 12002

private def kaSpuriousAfterIcmpTr : List (Entry Unit) :=
  estPrefix ++ [.user 3 (.setKeepAlive true 10000), .sent kaProbe1 sMore, .sent kaProbe2 sMore,
    .icmp 11500 softIcmp, .report 11500 (.icmp false 3 1),
    .sent { kaAbortRst with t := 12002 } sMore, .wire (.closed 12002 .abort),
    .report 12002 .aborted]

private def kaEarlyDeadlineTr : List (Entry Unit) :=
  estPrefix ++ [.user 3 (.setKeepAlive true 10000), .sent kaProbe1 sMore, .sent kaProbe2 sMore] ++
    kaAbortTail 11500

private def kaBadSeqRstTr : List (Entry Unit) :=
  estPrefix ++ [.user 3 (.setKeepAlive true 10000), .sent kaProbe1 sMore, .sent kaProbe2 sMore,
    .keepAliveExpired 12002, .sent (mkTx 12002 1000 0 fRst) sMore,
    .wire (.closed 12002 .abort), .report 12002 .aborted]

private def kaOneProbeTr : List (Entry Unit) :=
  estPrefix ++ [.user 3 (.setKeepAlive true 10000), .sent kaProbe1 sMore] ++
    kaAbortTail 11002

private def kaAnsweredProbeTr : List (Entry Unit) :=
  estPrefix ++ [.user 3 (.setKeepAlive true 10000), .sent kaProbe1 sMore, .sent kaProbe2 sMore,
    .received peerKaAck rMore] ++ kaAbortTail 12002

private def kaWithUserTimeoutTr : List (Entry Unit) :=
  estPrefix ++ [.user 3 (.setKeepAlive true 10000), .user 4 (.setUserTimeout (some 60000)),
    .sent kaProbe1 sMore, .sent kaProbe2 sMore] ++ kaAbortTail 12002

private theorem abort_only_timer_keepAlive (tr : List (Entry Unit)) (i t : Nat)
    (hi : tr[i]? = some (.wire (.closed t .abort)))
    (hno : ∀ j < i, ∀ e, tr[j]? = some e →
      (∃ x m, e = .sent x m) ∨ (∃ x m, e = .received x m) ∨
      (∃ t' k, e = .user t' (.setKeepAlive true k)) ∨
      (∃ t' u, e = .user t' (.setUserTimeout u)) ∨
      (∃ t', e = .keepAliveExpired t') ∨
      (∃ t', e = .icmp t' softIcmp) ∨
      (∃ t' r, e = .report t' r))
    (h6 : ∀ j < i, ∀ x m, tr[j]? = some (.received x m) →
      synSentNoRoomAbort agreed (proj (tr.take j)) x = false)
    (h3 : ∀ j < i, ∀ t' e, tr[j]? = some (.icmp t' e) → e.hard = false)
    (kcfg : Option EndpointConfig) (hab : AbortCloseOk net agreed tr kcfg) :
    ∃ cfg, kcfg = some cfg ∧
      ∃ j te, inResponse tr j i = true ∧ tr[j]? = some (.keepAliveExpired te) ∧
        let q := tr.take j
        let p := proj q
        earliestOutstanding agreed p = none ∧
        (keepAliveNow cfg q).1 = true ∧
        userTimeoutNow q = none ∧
        2 ≤ keepAlivesUnanswered agreed p ∧
        (∀ tk, lastKeepAliveTime agreed p = some tk →
          (tk : Rat) + (rtoAfter cfg.rto agreed q).rto ≤ (te : Rat)) ∧
        ∃ k x m, j < k ∧ k < i ∧ inResponse tr j k = true ∧ tr[k]? = some (.sent x m) ∧
          x.seg.header.flags.rst = true ∧ x.seg.header.flags.ack = false ∧
          x.seg.header.flags.syn = false ∧ x.seg.header.flags.fin = false ∧
          x.seg.header.seq = (sndState agreed (proj (tr.take k))).nxt := by
  rcases hab i t hi with ⟨j, hj, _, hjt⟩ | ⟨j, hj, _, _, _, hjt, _⟩ |
    ⟨j, hj, t', e', hjt, hhard, _⟩ | ⟨j, hj, _, hjt, _⟩ | ⟨j, hj, _, hjt⟩ |
    ⟨j, hres, x, m, hjt, hsr⟩ | hka
  · rcases hno j hj _ hjt with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  · rcases hno j hj _ hjt with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  · have hfalse := h3 j hj t' e' hjt
    rw [hfalse] at hhard
    cases hhard
  · rcases hno j hj _ hjt with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  · rcases hno j hj _ hjt with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  · have hfalse := h6 j (lt_of_inResponse hres) x m hjt
    rw [hfalse] at hsr
    cases hsr
  · exact hka

/-- **Positive (`keepAliveAbortCfg = some ecfg`):** with `.keepAliveExpired` after
two unanswered keep-alive probes, keep-alives enabled, nothing outstanding, no user
timeout in force, at least one RTO elapsed since the second probe, and an active
`<SEQ=SND.NXT><CTL=RST>` in the same response, `AbortCloseOk` allows closing
with `.abort`. -/
theorem keep_alive_probe_limit_abort_pos :
    AbortCloseOk net agreed kaTwoProbesTr (some ecfg) := by
  intro i t hi
  have hlen : i < 10 := by
    simpa [kaTwoProbesTr, estPrefix, kaAbortTail] using (List.getElem?_eq_some_iff.mp hi).1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by
      omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [kaTwoProbesTr, estPrefix, kaAbortTail, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi <;>
    try (cases hi; done)
  cases hi
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ecfg, rfl, 6, 12002,
    by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, fun tk htk => ?_, 7, { kaAbortRst with t := 12002 }, sMore,
    by omega, by omega, by decide +kernel, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩)))))
  have htk_eq : tk = 11002 := by
    have hlast : lastKeepAliveTime agreed (proj (kaTwoProbesTr.take 6)) = some 11002 := by
      decide +kernel
    rw [hlast] at htk
    exact Option.some.inj htk.symm
  have hrto_eq : (rtoAfter ecfg.rto agreed (kaTwoProbesTr.take 6)).rto = 1000 := by
    decide +kernel
  rw [htk_eq, hrto_eq]
  norm_num

/-- Both canonical `TimerManagedOk` and `AbortCloseOk` hold together on `kaTwoProbesTr`
when `keepAliveAbortCfg = some ecfg`. -/
theorem keep_alive_probe_limit_timer_managed_and_abort_ok :
    TimerManagedOk ecfg.rto agreed kaTwoProbesTr ∧
    AbortCloseOk net agreed kaTwoProbesTr (some ecfg) := by
  refine ⟨⟨?_, ?_⟩, keep_alive_probe_limit_abort_pos⟩
  · intro i t hi
    have hlen : i < 10 := by
      simpa [kaTwoProbesTr, estPrefix, kaAbortTail] using (List.getElem?_eq_some_iff.mp hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by
        omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kaTwoProbesTr, estPrefix, kaAbortTail] at hi
  · intro i j t x m hij hi
    have hlen : i < 10 := by
      simpa [kaTwoProbesTr, estPrefix, kaAbortTail] using (List.getElem?_eq_some_iff.mp hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by
        omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kaTwoProbesTr, estPrefix, kaAbortTail] at hi

/-- **Positive (soft ICMP followed by independent timer abort):** `IcmpOk`,
`TimerManagedOk`, and `AbortCloseOk` all hold together when a soft ICMP error is
reported and later an independent `.keepAliveExpired` timer triggers the active
`<RST>` abort. -/
theorem soft_icmp_then_keep_alive_abort_ok :
    IcmpOk ecfg agreed kaSoftIcmpThenAbortTr ∧
    TimerManagedOk ecfg.rto agreed kaSoftIcmpThenAbortTr ∧
    AbortCloseOk net agreed kaSoftIcmpThenAbortTr (some ecfg) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i t c hi
    have hlen : i < 12 := by
      simpa [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] using (List.getElem?_eq_some_iff.mp hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] at hi
  · intro i t e hi _
    have hlen : i < 12 := by
      simpa [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] using (List.getElem?_eq_some_iff.mp hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] at hi
    obtain ⟨rfl, rfl⟩ := hi
    refine ⟨fun _ _ _ => ⟨11500, by
      have hiv6 : softIcmp.ipv6 = false := by decide
      have htp : softIcmp.type = 3 := by decide
      have hcd : softIcmp.code = 1 := by decide
      rw [hiv6, htp, hcd]; rfl⟩, fun _ k hik hrep => ?_⟩
    rcases Nat.lt_trichotomy k 8 with hklt | rfl | hk8
    · have hk7 : k = 7 := by omega
      subst hk7
      exact ⟨fun x m hx => by simp [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] at hx,
        fun t' ht' => by simp [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] at ht'⟩
    · exact ⟨fun x m hx => by simp [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] at hx,
        fun t' ht' => by simp [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] at ht'⟩
    · have h8 := hrep 8 (by omega) hk8
      simp [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] at h8
  · intro i t hi
    have hlen : i < 12 := by
      simpa [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] using (List.getElem?_eq_some_iff.mp hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] at hi
  · intro i j t x m hij hi
    have hlen : i < 12 := by
      simpa [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] using (List.getElem?_eq_some_iff.mp hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] at hi
  · intro i t hi
    have hlen : i < 12 := by
      simpa [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail] using (List.getElem?_eq_some_iff.mp hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [kaSoftIcmpThenAbortTr, estPrefix, kaAbortTail, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi <;>
      try (cases hi; done)
    cases hi
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ecfg, rfl, 8, 12002,
      by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, fun tk htk => ?_, 9, { kaAbortRst with t := 12002 }, sMore,
      by omega, by omega, by decide +kernel, rfl,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩)))))
    have htk_eq : tk = 11002 := by
      have hlast : lastKeepAliveTime agreed (proj (kaSoftIcmpThenAbortTr.take 8)) = some 11002 := by
        decide +kernel
      rw [hlast] at htk
      exact Option.some.inj htk.symm
    have hrto_eq : (rtoAfter ecfg.rto agreed (kaSoftIcmpThenAbortTr.take 8)).rto = 1000 := by
      decide +kernel
    rw [htk_eq, hrto_eq]
    norm_num

/-- **Negative (default canonical profile `none`):** when the keep-alive abort-RST
profile is disabled, even the valid keep-alive probe-limit abort is rejected by
`AbortCloseOk`. -/
theorem keep_alive_probe_limit_canonical_neg :
    ¬ AbortCloseOk net agreed kaTwoProbesTr := by
  intro hab
  obtain ⟨_, hnone, -⟩ := abort_only_timer_keepAlive kaTwoProbesTr 8 12002 rfl
    (by
      intro j hj e he
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [kaTwoProbesTr, estPrefix, kaAbortTail] at he <;> subst he
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inl ⟨_, _, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))
      · exact Or.inl ⟨_, _, rfl⟩)
    (by
      intro j hj x m hr
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [kaTwoProbesTr, estPrefix, kaAbortTail] at hr
      obtain ⟨rfl, rfl⟩ := hr
      decide +kernel)
    (by
      intro j hj t' e hi
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [kaTwoProbesTr, estPrefix, kaAbortTail] at hi)
    none hab
  cases hnone

/-- **Negative (spurious reset after soft ICMP without `.keepAliveExpired`):** even
with the native profile enabled, sending an active `<RST>` and closing directly after a
soft ICMP report without `.keepAliveExpired` fails BOTH `IcmpOk` and `AbortCloseOk`. -/
theorem spurious_reset_after_icmp_neg :
    ¬ IcmpOk ecfg agreed kaSpuriousAfterIcmpTr ∧
    ¬ AbortCloseOk net agreed kaSpuriousAfterIcmpTr (some ecfg) := by
  refine ⟨?_, ?_⟩
  · intro ⟨_, hicmp⟩
    have h8 := (hicmp 6 11500 softIcmp rfl (by decide)).2 (by decide) 8 (by decide)
      (fun j hj1 hj2 => by
        have : j = 7 := by omega
        subst this
        exact ⟨11500, .icmp false 3 1, rfl⟩)
    have hne := h8.1 { kaAbortRst with t := 12002 } sMore rfl rfl
    exact hne (by decide +kernel)
  · intro hab
    obtain ⟨_, _, j, te, hres, hjt, _⟩ :=
      abort_only_timer_keepAlive kaSpuriousAfterIcmpTr 9 12002 rfl
        (by
          intro j hj e he
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by
              omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [kaSpuriousAfterIcmpTr, estPrefix] at he <;> subst he
          · exact Or.inl ⟨_, _, rfl⟩
          · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
          · exact Or.inl ⟨_, _, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
          · exact Or.inl ⟨_, _, rfl⟩
          · exact Or.inl ⟨_, _, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))))
          · exact Or.inl ⟨_, _, rfl⟩)
        (by
          intro j hj x m hr
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by
              omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [kaSpuriousAfterIcmpTr, estPrefix] at hr
          obtain ⟨rfl, rfl⟩ := hr
          decide +kernel)
        (by
          intro j hj t' e hi
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by
              omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [kaSpuriousAfterIcmpTr, estPrefix] at hi
          obtain ⟨rfl, rfl⟩ := hi
          decide)
        (some ecfg) hab
    have hjlt := lt_of_inResponse hres
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by
        omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kaSpuriousAfterIcmpTr, estPrefix] at hjt

/-- **Negative (fabricated early timer deadline):** `.keepAliveExpired 11500` before
`lastKeepAliveTime + RTO` (`11002 + 1000 = 12002`) is rejected by `AbortCloseOk`. -/
theorem fabricated_early_timer_deadline_neg :
    ¬ AbortCloseOk net agreed kaEarlyDeadlineTr (some ecfg) := by
  intro hab
  obtain ⟨cfg', hcfg', j, te, hres, hjt, _, _, _, _, hdl, _⟩ :=
    abort_only_timer_keepAlive kaEarlyDeadlineTr 8 11500 rfl
      (by
        intro j hj e he
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaEarlyDeadlineTr, estPrefix, kaAbortTail] at he <;> subst he
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))
        · exact Or.inl ⟨_, _, rfl⟩)
      (by
        intro j hj x m hr
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaEarlyDeadlineTr, estPrefix, kaAbortTail] at hr
        obtain ⟨rfl, rfl⟩ := hr
        decide +kernel)
      (by
        intro j hj t' e hi
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaEarlyDeadlineTr, estPrefix, kaAbortTail] at hi)
      (some ecfg) hab
  obtain rfl := Option.some.inj hcfg'.symm
  have hjlt := lt_of_inResponse hres
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kaEarlyDeadlineTr, estPrefix, kaAbortTail] at hjt
  subst hjt
  have hle := hdl 11002 (by decide +kernel)
  have hrto_eq : (rtoAfter ecfg.rto agreed (kaEarlyDeadlineTr.take 6)).rto = 1000 := by
    decide +kernel
  rw [hrto_eq] at hle
  norm_num at hle

/-- **Negative (wrong `<RST>` sequence number in response):** a `.keepAliveExpired`
followed by a `<RST>` whose `SEG.SEQ ≠ SND.NXT` is rejected by `AbortCloseOk`. -/
theorem bad_rst_seq_keep_alive_neg :
    ¬ AbortCloseOk net agreed kaBadSeqRstTr (some ecfg) := by
  intro hab
  obtain ⟨_, _, j, te, hres, hjt, _, _, _, _, _, k, x, m, hjk, hki, _, hkx, _, _, _, _, hseq⟩ :=
    abort_only_timer_keepAlive kaBadSeqRstTr 8 12002 rfl
      (by
        intro j hj e he
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaBadSeqRstTr, estPrefix] at he <;> subst he
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))
        · exact Or.inl ⟨_, _, rfl⟩)
      (by
        intro j hj x m hr
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaBadSeqRstTr, estPrefix] at hr
        obtain ⟨rfl, rfl⟩ := hr
        decide +kernel)
      (by
        intro j hj t' e hi
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaBadSeqRstTr, estPrefix] at hi)
      (some ecfg) hab
  have hjlt := lt_of_inResponse hres
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kaBadSeqRstTr, estPrefix] at hjt
  have hk7 : k = 7 := by omega
  subst hk7
  simp [kaBadSeqRstTr, estPrefix] at hkx
  obtain ⟨rfl, rfl⟩ := hkx
  revert hseq
  decide +kernel

/-- **Negative (single unanswered probe, MUST-29):** even with the profile enabled,
one unanswered probe (`keepAlivesUnanswered = 1 < 2`) is rejected by `AbortCloseOk`. -/
theorem keep_alive_one_probe_neg :
    ¬ AbortCloseOk net agreed kaOneProbeTr (some ecfg) := by
  intro hab
  obtain ⟨_, _, j, te, hres, hjt, _, _, _, hcnt, _⟩ :=
    abort_only_timer_keepAlive kaOneProbeTr 7 11002 rfl
      (by
        intro j hj e he
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaOneProbeTr, estPrefix, kaAbortTail] at he <;> subst he
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))
        · exact Or.inl ⟨_, _, rfl⟩)
      (by
        intro j hj x m hr
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaOneProbeTr, estPrefix, kaAbortTail] at hr
        obtain ⟨rfl, rfl⟩ := hr
        decide +kernel)
      (by
        intro j hj t' e hi
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaOneProbeTr, estPrefix, kaAbortTail] at hi)
      (some ecfg) hab
  have hjlt := lt_of_inResponse hres
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kaOneProbeTr, estPrefix, kaAbortTail] at hjt
  revert hcnt; decide +kernel

/-- **Negative (answered probe):** when a processed peer ACK resets
`keepAlivesUnanswered` back to `0`, `AbortCloseOk` rejects the abort even with
the profile enabled. -/
theorem keep_alive_answered_probe_neg :
    ¬ AbortCloseOk net agreed kaAnsweredProbeTr (some ecfg) := by
  intro hab
  obtain ⟨_, _, j, te, hres, hjt, _, _, _, hcnt, _⟩ :=
    abort_only_timer_keepAlive kaAnsweredProbeTr 9 12002 rfl
      (by
        intro j hj e he
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by
            omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaAnsweredProbeTr, estPrefix, kaAbortTail] at he <;> subst he
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))
        · exact Or.inl ⟨_, _, rfl⟩)
      (by
        intro j hj x m hr
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by
            omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaAnsweredProbeTr, estPrefix, kaAbortTail] at hr <;>
          rcases hr with ⟨rfl, rfl⟩ <;> decide +kernel)
      (by
        intro j hj t' e hi
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by
            omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaAnsweredProbeTr, estPrefix, kaAbortTail] at hi)
      (some ecfg) hab
  have hjlt := lt_of_inResponse hres
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by
      omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kaAnsweredProbeTr, estPrefix, kaAbortTail] at hjt
  revert hcnt; decide +kernel

/-- **Negative (finite user timeout precedence):** when a finite user timeout is in
force (`userTimeoutNow = some 60000 ≠ none`), keep-alive probe-limit abort with
active `<RST>` is suppressed and rejected by `AbortCloseOk`. -/
theorem keep_alive_user_timeout_precedence_neg :
    ¬ AbortCloseOk net agreed kaWithUserTimeoutTr (some ecfg) := by
  intro hab
  obtain ⟨_, _, j, te, hres, hjt, _, _, hut, _⟩ :=
    abort_only_timer_keepAlive kaWithUserTimeoutTr 9 12002 rfl
      (by
        intro j hj e he
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by
            omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaWithUserTimeoutTr, estPrefix, kaAbortTail] at he <;> subst he
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inl ⟨_, _, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))
        · exact Or.inl ⟨_, _, rfl⟩)
      (by
        intro j hj x m hr
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by
            omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaWithUserTimeoutTr, estPrefix, kaAbortTail] at hr
        obtain ⟨rfl, rfl⟩ := hr
        decide +kernel)
      (by
        intro j hj t' e hi
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by
            omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [kaWithUserTimeoutTr, estPrefix, kaAbortTail] at hi)
      (some ecfg) hab
  have hjlt := lt_of_inResponse hres
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by
      omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kaWithUserTimeoutTr, estPrefix, kaAbortTail] at hjt
  revert hut; decide +kernel

end TcpProtoSpec.KeepAliveAbortRstWitnesses
