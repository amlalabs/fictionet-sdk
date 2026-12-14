import TcpProtoSpec.Handshake.Part1

namespace TcpProtoSpec.Handshake

open TcpProtoSpec TcpProtoSpec.Progress TcpProtoSpec.ResetProgress TcpProtoSpec.Replies

/-! ## The network between two endpoints -/

private theorem timesOk_getElem_le : ∀ (l : List Event), TimesOk l →
    ∀ (i j : Nat), i ≤ j → (hi : i < l.length) → (hj : j < l.length) → l[i].time ≤ l[j].time
  | [], _, _, _, _, hi, _ => by cases hi
  | [_], _, i, j, _, hi, hj => by
    have hi0 : i = 0 := by simp at hi; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0; subst hj0; exact Nat.le_refl _
  | a :: b :: rest, ⟨hab, hrest⟩, i, j, hij, hi, hj => by
    cases i with
    | zero =>
      cases j with
      | zero => exact Nat.le_refl _
      | succ j' =>
        have h1 := timesOk_getElem_le (b :: rest) hrest 0 j' (Nat.zero_le _)
          (Nat.succ_pos _) (by simpa using hj)
        exact Nat.le_trans hab h1
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact timesOk_getElem_le (b :: rest) hrest i' j' (by omega)
          (by simpa using hi) (by simpa using hj)

private theorem time_mono {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {r : Nat → Event}
    (hv : ∀ n, ValidTrace cfgOf secret net tolPpm a (pre r n))
    {i j : Nat} (hij : i ≤ j) : (r i).time ≤ (r j).time := by
  have htok := (hv (j + 1)).2.2.2.2.2.2.1
  have h := timesOk_getElem_le (pre r (j + 1)) htok i j hij
    (by simp [pre]; omega) (by simp [pre])
  simpa [pre] using h

/-- One direction of the network between two endpoints, whose runs are `ra`
and `rb`: every segment `rb` takes is one `ra` sent (the same octets, which
`rb` decodes as the segment `ra` encoded), addressed between the two hosts
(IP reports no broadcast or multicast destination and a valid source,
`StackBoundary.Arrival`), and strictly after it was sent on a common clock;
and every segment `ra` sends, `rb` takes: the network keeps delivering.
Order and duplication are free. -/
structure Carries (ra rb : Nat → Event) : Prop where
  taken : ∀ j y, rb j = .received y → ∃ i x, ra i = .sent x ∧ y.bytes = x.bytes ∧ y.seg = x.seg ∧
    y.arrival.broadcastDestination = false ∧ y.arrival.sourceValid = true ∧
    y.arrival.sourceUnspecified = false ∧ x.t < y.t
  fair : ∀ i x, ra i = .sent x → ∃ j y, rb j = .received y ∧ y.bytes = x.bytes ∧ y.seg = x.seg ∧ x.t < y.t

/-! ## The passive side -/

section Passive

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
  {tolPpm : Nat} {a : Agreed} {rb : Nat → Event}
  (hv : ∀ n, ValidTrace cfgOf secret net tolPpm a (pre rb n))
  (hpass : ∀ n, !(ourSyns (pre rb n)).any (·.isInitialSyn) = true)
include hv hpass

/-- A passive side sends nothing before its first segment arrives: in
LISTEN it has nothing to answer and opens nothing (§3.10.7.2). -/
theorem passive_quiet (j0 : Nat) (hfirst : ∀ m < j0, ∀ y, rb m ≠ .received y) :
    ∀ m ≤ j0, txs (pre rb m) = [] ∧ rxs (pre rb m) = [] ∧ owedReplies a (pre rb m) = [] := by
  intro m
  induction m with
  | zero => intro _; exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨ht, hrx, ho⟩ := ih (by omega)
    rw [pre_succ]
    cases hr : rb m with
    | received y => exact absurd hr (hfirst m (by omega) y)
    | sent x =>
      exfalso
      have hph : phase a (pre rb m) = .start := by
        simp [phase, established, peerSyn, ourSyns, hrx, ht]
      have hsy : synced a (pre rb m) = false := by simp [synced, hph]
      have hs := (sendOk_at hv m x hr).2.1
      unfold SendRules at hs
      have h3 := hs.2.2.1
      rw [ho] at h3
      have hrst : x.seg.header.flags.rst = false := by
        cases h : x.seg.header.flags.rst with
        | false => rfl
        | true => have := (h3 h).1; simp [abortMayRst, hsy] at this
      have hsyn : x.seg.header.flags.syn = true := by
        cases h : x.seg.header.flags.syn with
        | true => rfl
        | false => have := (hs.2.2.2.2.2.2.1 h hrst).1; rw [hsy] at this; cases this
      have hack : x.seg.header.flags.ack = false := by
        cases h : x.seg.header.flags.ack with
        | false => rfl
        | true => have := (hs.2.2.2.2.2.1 hsyn h).1; simp [peerSyn, hrx] at this
      have hos : ourSyns (pre rb m) = [] := by simp [ourSyns, ht]
      have hp := hpass (m + 1)
      rw [pre_succ, hr, ourSyns_sent, hos] at hp
      simp [Segment.isSyn, hsyn, Segment.isInitialSyn, hack] at hp
    | closed t c => exact ⟨by rw [txs_snoc, ht]; rfl, by rw [rxs_snoc, hrx]; rfl,
        by rw [owedReplies_append, ho]; rfl⟩
    | cwndReduced t => exact ⟨by rw [txs_snoc, ht]; rfl, by rw [rxs_snoc, hrx]; rfl,
        by rw [owedReplies_append, ho]; rfl⟩
    | pathMtuReduced t k => exact ⟨by rw [txs_snoc, ht]; rfl, by rw [rxs_snoc, hrx]; rfl,
        by rw [owedReplies_append, ho]; rfl⟩
    | pathMtuConfirmed t k => exact ⟨by rw [txs_snoc, ht]; rfl, by rw [rxs_snoc, hrx]; rfl,
        by rw [owedReplies_append, ho]; rfl⟩
    | pathProbeRequested t y k => exact ⟨by rw [txs_snoc, ht]; rfl, by rw [rxs_snoc, hrx]; rfl,
        by rw [owedReplies_append, ho]; rfl⟩
    | closeRequested t => exact ⟨by rw [txs_snoc, ht]; rfl, by rw [rxs_snoc, hrx]; rfl,
        by rw [owedReplies_append, ho]; rfl⟩

/-- A passive side that receives no ACK and no initial SYN before `j0` stays
quiet in `.start`: it sends nothing, takes no peer SYN, and owes no replies. -/
theorem passive_quiet_no_init (j0 : Nat)
    (hno_ack : ∀ m < j0, ∀ y, rb m = .received y → y.seg.header.flags.ack = false)
    (hfirst : ∀ m < j0, ∀ y, rb m = .received y →
      ¬(y.seg.isInitialSyn = true ∧ y.seg.header.flags.rst = false)) :
    ∀ m ≤ j0, txs (pre rb m) = [] ∧ peerSyn (pre rb m) = none ∧ owedReplies a (pre rb m) = [] := by
  intro m
  induction m with
  | zero => intro _; exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨ht, hps, ho⟩ := ih (by omega)
    have hph : phase a (pre rb m) = .start := by
      simp [phase, established, hps, ourSyns, ht]
    have hsy : synced a (pre rb m) = false := by simp [synced, hph]
    rw [pre_succ]
    cases hr : rb m with
    | received y =>
      have hack_f : y.seg.header.flags.ack = false := hno_ack m (by omega) y hr
      have hnot_init := hfirst m (by omega) y hr
      have hrecv := recvOk_at hv m y hr
      have hact := hrecv.2.2.2.2.2.2.2.1
      have hdrop : y.d.action = .dropSilent := by
        split at hact
        · exact hact
        · unfold ActionOk at hact
          rw [hph] at hact
          simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hack_f] at hact
          cases hrst : y.seg.header.flags.rst with
          | true => simp only [hrst, ↓reduceIte] at hact; exact hact
          | false =>
            have hnsyn : y.seg.header.flags.syn = false := by
              cases hs : y.seg.header.flags.syn with
              | false => rfl
              | true =>
                exact absurd ⟨by simp [Segment.isInitialSyn, hs, hack_f], hrst⟩ hnot_init
            simp only [hrst, hnsyn, Bool.false_eq_true, ↓reduceIte] at hact
            exact hact
      refine ⟨by rw [txs_snoc, ht]; rfl, ?_, ?_⟩
      · unfold peerSyn; rw [rxs_snoc, Event.rx?, Option.toList_some, List.find?_append]
        change (peerSyn (pre rb m)).or _ = none
        rw [hps]; simp [hdrop]
      · rw [owedReplies_append, ho]
        simp [owedStep, demandedReply, hdrop]
    | sent x =>
      exfalso
      have hs := (sendOk_at hv m x hr).2.1
      unfold SendRules at hs
      have h3 := hs.2.2.1
      rw [ho] at h3
      have hrst : x.seg.header.flags.rst = false := by
        cases h : x.seg.header.flags.rst with
        | false => rfl
        | true => have := (h3 h).1; simp [abortMayRst, hsy] at this
      have hsyn : x.seg.header.flags.syn = true := by
        cases h : x.seg.header.flags.syn with
        | true => rfl
        | false => have := (hs.2.2.2.2.2.2.1 h hrst).1; rw [hsy] at this; cases this
      have hack : x.seg.header.flags.ack = false := by
        cases h : x.seg.header.flags.ack with
        | false => rfl
        | true => have := (hs.2.2.2.2.2.1 hsyn h).1; rw [hps] at this; cases this
      have hos : ourSyns (pre rb m) = [] := by simp [ourSyns, ht]
      have hp := hpass (m + 1)
      rw [pre_succ, hr, ourSyns_sent, hos] at hp
      simp [Segment.isSyn, hsyn, Segment.isInitialSyn, hack] at hp
    | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
    | pathProbeRequested _ _ _ | closeRequested _ =>
      exact ⟨by rw [txs_snoc, ht]; rfl,
        by unfold peerSyn; rw [rxs_snoc]; simp only [Event.rx?, Option.toList_none, List.append_nil]; exact hps,
        by rw [owedReplies_append, ho]; rfl⟩

/-- **LISTEN (§3.10.7.2).** The passive side's first initial `<SYN>` (with no
prior ACK), sent from a unicast host, is processed and owes `<SYN,ACK>`
("ISS should be selected and a SYN segment sent of the form
<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>"). -/
theorem passive_first (hloc : net.localGroup = false) (j0 : Nat)
    (hno_ack : ∀ m < j0, ∀ y, rb m = .received y → y.seg.header.flags.ack = false)
    (hfirst : ∀ m < j0, ∀ y, rb m = .received y →
      ¬(y.seg.isInitialSyn = true ∧ y.seg.header.flags.rst = false))
    (y0 : Rx) (hy0 : rb j0 = .received y0)
    (hinit : y0.seg.isInitialSyn = true) (hrst : y0.seg.header.flags.rst = false)
    (hroom : noSendRoom (pathLimit ((cfgOf secret).pathVersion net.version) (pre rb j0))
      (tsUsedWith y0.d.timestampOffer y0.seg) y0.seg = false)
    (hfacts : y0.arrival.broadcastDestination = false ∧ y0.arrival.sourceValid = true ∧
      y0.arrival.sourceUnspecified = false) :
    y0.d.action = .process ∧ owedReplies a (pre rb (j0 + 1)) = [.synAck] := by
  obtain ⟨ht, hps, ho⟩ := passive_quiet_no_init hv hpass j0 hno_ack hfirst j0 (Nat.le_refl _)
  have hph : phase a (pre rb j0) = .start := by
    simp [phase, established, hps, ourSyns, ht]
  have hrecv := recvOk_at hv j0 y0 hy0
  have hact := hrecv.2.2.2.2.2.2.2.1
  have hdisc : (discardsSyn y0.arrival || (y0.seg.header.flags.syn && net.localGroup)) = false := by
    simp [discardsSyn, hfacts.1, hfacts.2.1, hfacts.2.2, hloc]
  rw [hdisc] at hact
  simp only [Bool.false_eq_true, ↓reduceIte] at hact
  unfold ActionOk at hact
  rw [hph] at hact
  have hsyn : y0.seg.header.flags.syn = true := by
    simp only [Segment.isInitialSyn, Bool.and_eq_true] at hinit; exact hinit.1
  have hack : y0.seg.header.flags.ack = false := by
    simp only [Segment.isInitialSyn, Bool.and_eq_true, Bool.not_eq_true'] at hinit; exact hinit.2
  simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hack, hrst, hsyn, hroom, false_and, or_false] at hact
  refine ⟨hact, ?_⟩
  rw [pre_succ, owedReplies_append, ho, hy0]
  simp [owedStep, demandedReply, queueDemand, hact, hph]

/-- A SYN segment of the passive side is a <SYN,ACK> whose ACK field is
RCV.NXT (§3.10.7.2 "<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>"). RCV.NXT is the
peer's SYN's sequence number + 1 until a segment taken in FIN-WAIT-1 moves
it before our SYN is acknowledged (§3.10.7.4). -/
theorem passive_syn_seg (m : Nat) (z : Tx) (hz : rb m = .sent z) (hsyn : z.seg.header.flags.syn = true) :
    z.seg.header.flags.ack = true ∧ z.seg.header.flags.rst = false ∧
      (peerSyn (pre rb m)).isSome = true ∧ RcvNxtOk a (pre rb m) z.seg.header.ack := by
  have hs := (sendOk_at hv m z hz).2.1
  unfold SendRules at hs
  have hrst : z.seg.header.flags.rst = false := by
    cases h : z.seg.header.flags.rst with
    | false => rfl
    | true => rw [rst_no_syn hv m z hz h] at hsyn; cases hsyn
  have hack : z.seg.header.flags.ack = true := by
    cases h : z.seg.header.flags.ack with
    | true => rfl
    | false =>
      exfalso
      have hp := hpass (m + 1)
      rw [pre_succ, hz] at hp
      simp [ourSyns_sent, Segment.isSyn, hsyn, Segment.isInitialSyn, h] at hp
  obtain ⟨hps, _, hnxt⟩ := hs.2.2.2.2.2.1 hsyn hack
  exact ⟨hack, hrst, hps, hnxt⟩

end Passive

/-! ## The handshake completes -/

/-- **Liveness of the active open.** Two endpoints with endless runs `ra`
(active) and `rb` (passive), each a correct log at every prefix, joined
both ways by a network that keeps delivering (`Carries`), on unicast
addresses; the passive side never sends an initial <SYN>, its clock grows
and it sends the replies it owes (`RepliesSent`). Once the active side has
sent its <SYN>, its connection becomes established: the peer's <SYN,ACK>
is taken and its own SYN acknowledged (RFC 9293 §3.5 Figure 6, §3.10.7.2,
§3.10.7.3). Each side leaves room for data for the SYN it takes, at its
MMS_S then (`noSendRoom`, `hroomA` for the passive side, `hroomB` for the
active side): one that leaves none may be answered with a reset.
Its ACK field is the peer's ISN + 1 (`hackB`): RCV.NXT, which a segment
taken in FIN-WAIT-1 before the passive side's SYN is acknowledged would
move (§3.10.7.4). -/
theorem active_established
    {SecretA : Type} {cfgOfA : SecretA → LocalConfig} {secA : SecretA} {netA : Network} {tolA : Nat}
    {aA : Agreed} {ra : Nat → Event}
    {SecretB : Type} {cfgOfB : SecretB → LocalConfig} {secB : SecretB} {netB : Network} {tolB : Nat}
    {aB : Agreed} {rb : Nat → Event}
    (hva : ∀ n, ValidTrace cfgOfA secA netA tolA aA (pre ra n))
    (hvb : ∀ n, ValidTrace cfgOfB secB netB tolB aB (pre rb n))
    (hpass : ∀ n, !(ourSyns (pre rb n)).any (·.isInitialSyn) = true)
    (hlocA : netA.localGroup = false) (hlocB : netB.localGroup = false)
    (hab : Carries ra rb) (hba : Carries rb ra)
    (htimeB : ∀ t, ∃ n, t ≤ (rb n).time) (hrepB : RepliesSent aB rb)
    (hroomA : ∀ j y, rb j = .received y → y.seg.header.flags.syn = true →
      noSendRoom (pathLimit ((cfgOfB secB).pathVersion netB.version) (pre rb j)) true y.seg = false)
    (hroomB : ∀ i y, ra i = .received y → y.seg.header.flags.syn = true →
      noSendRoom (pathLimit ((cfgOfA secA).pathVersion netA.version) (pre ra i)) true y.seg = false)
    (hackB : ∀ m z, rb m = .sent z → z.seg.header.flags.syn = true →
      ∀ ps, peerSyn (pre rb m) = some ps → z.seg.header.ack = ps.seg.header.seq + 1)
    (hechoA : ∀ i y, ra i = .received y → (cfgOfA secA).checkSynSentTsEcho = true →
      synSentUnsentEcho (cfgOfA secA) (pre ra i) y = false)
    (i0 : Nat) (x0 : Tx) (hx0 : ra i0 = .sent x0) (hsyn0 : x0.seg.isInitialSyn = true) :
    ∃ n, established aA (pre ra n) = true := by
  have hsyn0' : x0.seg.header.flags.syn = true := by
    simp only [Segment.isInitialSyn, Bool.and_eq_true] at hsyn0; exact hsyn0.1
  -- Every SYN segment of the active side carries its ISS, `sA`.
  have hissA : ∀ m x, ra m = .sent x → x.seg.header.flags.syn = true → x.seg.header.seq = x0.seg.header.seq :=
    fun m x hm hs => syn_seq_eq hva m i0 x x0 hm hx0 hs hsyn0'
  -- Every SYN segment of the passive side acknowledges `sA`, and arrived after `ra` sent its SYN.
  have hsynB : ∀ m z, rb m = .sent z → z.seg.header.flags.syn = true →
      z.seg.header.flags.ack = true ∧ z.seg.header.flags.rst = false ∧
        z.seg.header.ack = x0.seg.header.seq + 1 ∧
        ∃ i_s xs, ra i_s = .sent xs ∧ xs.seg.header.flags.syn = true ∧ xs.t < z.t := by
    intro m z hz hs
    obtain ⟨hack, hrst, hpsS, -⟩ := passive_syn_seg hvb hpass m z hz hs
    obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.1 hpsS
    have hak := hackB m z hz hs ps hps
    obtain ⟨hmem, hpsyn, _⟩ := peerSyn_mem hps
    obtain ⟨j, hjlt, hj⟩ := mem_rxs_pre.1 hmem
    obtain ⟨i_s, xs, hi_s, _, hseg, _, _, _, hlt_xs⟩ := hab.taken j ps hj
    have hle_jz : ps.t ≤ z.t := by
      have hm := time_mono hvb (Nat.le_of_lt hjlt)
      rw [hj, hz] at hm; exact hm
    rw [hseg] at hpsyn hak
    exact ⟨hack, hrst, by rw [hak, hissA i_s xs hi_s hpsyn],
      i_s, xs, hi_s, hpsyn, Nat.lt_of_lt_of_le hlt_xs hle_jz⟩
  -- Helper: any segment `ra` receives at `i` matching a SYN segment `z` sent by `rb` with `z.t < y.t`
  -- arrives strictly after `ra` has already sent a SYN.
  have hsyns_before : ∀ m z i y, rb m = .sent z → z.seg.header.flags.syn = true →
      ra i = .received y → z.t < y.t → (ourSyns (pre ra i)).isEmpty = false := by
    intro m z i y hm hzsyn hi hlt_zy
    obtain ⟨_, _, _, i_s, xs, hi_s, hxsyn, hlt_xz⟩ := hsynB m z hm hzsyn
    have hlt_xy : xs.t < y.t := Nat.lt_trans hlt_xz hlt_zy
    have hlt_i : i_s < i := by
      by_contra hge
      have hle := time_mono hva (show i ≤ i_s by omega)
      rw [hi, hi_s] at hle
      exact absurd hlt_xy (Nat.not_lt.mpr hle)
    have hmem_tx : xs ∈ txs (pre ra i) := mem_txs_pre.2 ⟨i_s, hlt_i, hi_s⟩
    have hmem_syn : xs.seg ∈ ourSyns (pre ra i) := by
      simp only [ourSyns, List.mem_filter, List.mem_map]
      exact ⟨⟨xs, hmem_tx, rfl⟩, hxsyn⟩
    cases ho : ourSyns (pre ra i) with
    | nil => rw [ho] at hmem_syn; cases hmem_syn
    | cons _ _ => rfl
  -- Some segment is processed by the active side.
  have hex : ∃ i y, ra i = .received y ∧ y.d.action = .process := by
    by_contra hno
    have hnp_all : ∀ n, NoProcessed ra n := fun _ m _ y hy hp => hno ⟨m, y, hy, hp⟩
    -- While `ra` never processes any segment, every owed `.rst o` on `ra` comes from an ACK segment.
    have howed_rst_ack : ∀ n o, Reply.rst o ∈ owedReplies aA (pre ra n) → o.header.flags.ack = true := by
      intro n
      induction n with
      | zero => intro _ hm; cases hm
      | succ n ih =>
        intro o hm
        rw [pre_succ, owedReplies_append] at hm
        cases hr : ra n with
        | received y =>
          rw [hr] at hm; simp only [owedStep] at hm
          split at hm
          · cases hm
          · cases hd : demandedReply aA (pre ra n) y with
            | none => rw [hd] at hm; exact ih o (mem_settleOwed_rst hm)
            | some q =>
              rw [hd] at hm
              dsimp only at hm
              have hmem_or : Reply.rst o ∈ owedReplies aA (pre ra n) ∨ q = .rst o := by
                split at hm
                · simp only [List.mem_singleton] at hm; exact .inr hm.symm
                · rcases mem_queueDemand.mp hm with h1 | h2
                  · exact .inl (mem_settleOwed_rst h1)
                  · exact .inr h2.symm
              rcases hmem_or with h1 | rfl
              · exact ih o h1
              · have hact_rst : (y.d.action = .replyRst ∨ y.d.action = .rstClose) ∧ o = y.seg := by
                  unfold demandedReply at hd
                  cases ha : y.d.action with
                  | replyRst => rw [ha] at hd; simp at hd; exact ⟨.inl rfl, hd.symm⟩
                  | rstClose => rw [ha] at hd; simp at hd; exact ⟨.inr rfl, hd.symm⟩
                  | replyAck =>
                    cases retry : passiveSynRetry aA (pre ra n) y <;> simp [ha, retry] at hd
                  | process => exact absurd ha (hnp_all (n + 1) n (by omega) y hr)
                  | _ => rw [ha] at hd; simp at hd
                obtain ⟨hact_rst, rfl⟩ := hact_rst
                have hrecv := recvOk_at hva n y hr
                have hact := hrecv.2.2.2.2.2.2.2.1
                split at hact
                · rcases hact_rst with h1 | h1 <;> (rw [h1] at hact; cases hact)
                · unfold ActionOk at hact
                  rw [phase_noProcessed (hnp_all n)] at hact
                  cases hack_y : y.seg.header.flags.ack with
                  | true => rfl
                  | false =>
                    exfalso
                    cases hemp : (ourSyns (pre ra n)).isEmpty with
                    | true =>
                      simp only [hemp, ↓reduceIte, bne_self_eq_false, Bool.false_and,
                        Bool.false_eq_true, hack_y] at hact
                      split_ifs at hact <;> first
                        | (obtain ⟨m', z', hz', _, hseg', _⟩ := hba.taken n y hr
                           have hzs : z'.seg.header.flags.syn = true := by rwa [← hseg']
                           have hza := (hsynB m' z' hz' hzs).1
                           rw [← hseg', hack_y] at hza; cases hza)
                        | (rcases hact_rst with h1 | h1 <;> (rw [h1] at hact; cases hact))
                    | false =>
                      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hact
                      split at hact
                      · rcases hact_rst with h1 | h1 <;> (rw [h1] at hact; cases hact)
                      · simp only [hack_y, Bool.false_eq_true, false_and, and_false, ↓reduceIte] at hact
                        -- A <SYN> without ACK never reaches `ra`: every SYN of `rb` carries an ACK.
                        split_ifs at hact <;> first
                          | (obtain ⟨m', z', hz', _, hseg', _⟩ := hba.taken n y hr
                             have hzs : z'.seg.header.flags.syn = true := by rwa [← hseg']
                             have hza := (hsynB m' z' hz' hzs).1
                             rw [← hseg', hack_y] at hza; cases hza)
                          | (rcases hact_rst with h1 | h1 <;> (rw [h1] at hact; cases hact))
        | sent x =>
          rw [hr] at hm
          exact ih o ((owedStep_sent_sublist _).subset hm)
        | closed _ _ => rw [hr] at hm; simp [owedStep] at hm
        | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _
        | pathProbeRequested _ _ _ | closeRequested _ => rw [hr] at hm; exact ih o hm
    -- Hence `ra` never sends any segment with `ACK` set.
    have hno_ack_a : ∀ i x, ra i = .sent x → x.seg.header.flags.ack = false := by
      intro i x hi
      have hs := (sendOk_at hva i x hi).2.1
      unfold SendRules at hs
      have hsy := synced_noProcessed (a := aA) (hnp_all i)
      cases hrst : x.seg.header.flags.rst with
      | false =>
        have hsyn : x.seg.header.flags.syn = true := by
          cases h : x.seg.header.flags.syn with
          | true => rfl
          | false => have := (hs.2.2.2.2.2.2.1 h hrst).1; rw [hsy] at this; cases this
        cases hack : x.seg.header.flags.ack with
        | false => rfl
        | true =>
          have := (hs.2.2.2.2.2.1 hsyn hack).1
          rw [peerSyn_none (hnp_all i)] at this; cases this
      | true =>
        have h3 := hs.2.2.1
        cases ho : owedReplies aA (pre ra i) with
        | nil =>
          rw [ho] at h3
          have := (h3 hrst).1
          simp [abortMayRst, hsy] at this
        | cons q rest =>
          rw [ho] at h3
          have horig : ∃ o, Reply.rst o ∈ owedReplies aA (pre ra i) ∧ RstFormOk o x.seg := by
            rcases h3 with hq | ⟨_, hany⟩ | ⟨_, hab, _⟩ | retry
            · cases q with
              | ack _ | ackData | synAck => simp [ReplyOk, hrst] at hq
              | rst o => exact ⟨o, by rw [ho]; exact List.mem_cons_self, hq⟩
            · obtain ⟨q', hq'm, hq'⟩ := List.any_eq_true.mp hany
              cases q' with
              | rst o => exact ⟨o, by rw [ho]; exact hq'm, of_decide_eq_true hq'⟩
              | ack _ | ackData | synAck => cases hq'
            · simp [abortMayRst, hsy] at hab
            · rw [retryAckForm_of_rst hrst] at retry
              cases retry
          obtain ⟨o, hom, hrf⟩ := horig
          have hoack := howed_rst_ack i o hom
          have hrf2 := hrf.2.2.2.2.2.2.2
          simp only [hoack, ↓reduceIte] at hrf2
          exact hrf2.1
    have hno_ack_b : ∀ j y, rb j = .received y → y.seg.header.flags.ack = false := by
      intro j y hj
      obtain ⟨i, x, hi, _, hseg, _, _, _, _⟩ := hab.taken j y hj
      rw [hseg]; exact hno_ack_a i x hi
    -- `ra` sent an initial `<SYN>` `x0`, which `rb` receives; let `j0` be the first initial `<SYN>` `rb` takes.
    have hx0_nrst : x0.seg.header.flags.rst = false := by
      cases h : x0.seg.header.flags.rst with
      | false => rfl
      | true => rw [rst_no_syn hva i0 x0 hx0 h] at hsyn0'; cases hsyn0'
    have hrb : ∃ j y, rb j = .received y ∧ y.seg.isInitialSyn = true ∧ y.seg.header.flags.rst = false := by
      obtain ⟨j, y, hj, _, hseg, _⟩ := hab.fair i0 x0 hx0
      exact ⟨j, y, hj, by rw [hseg]; exact hsyn0, by rw [hseg]; exact hx0_nrst⟩
    classical
    let j0 := Nat.find hrb
    obtain ⟨y0, hy0, hinit0, hrst0⟩ := Nat.find_spec hrb
    have hfirst : ∀ m < j0, ∀ y, rb m = .received y →
        ¬(y.seg.isInitialSyn = true ∧ y.seg.header.flags.rst = false) :=
      fun m hm y hy h => Nat.find_min hrb hm ⟨y, hy, h.1, h.2⟩
    obtain ⟨i0', xs0, hi0', _, hseg0, hb1, hb2, hb3, _⟩ := hab.taken j0 y0 hy0
    have hy0_syn : xs0.seg.header.flags.syn = true := by
      rw [← hseg0]; simp only [Segment.isInitialSyn, Bool.and_eq_true] at hinit0; exact hinit0.1
    have hroom0 := noSendRoom_false_of_true _ (tsUsedWith y0.d.timestampOffer y0.seg) _
      (hroomA j0 y0 hy0 (by rw [hseg0]; exact hy0_syn))
    obtain ⟨_, howed⟩ := passive_first hvb hpass hlocB j0 (fun m _ => hno_ack_b m) hfirst y0 hy0 hinit0 hrst0 hroom0 ⟨hb1, hb2, hb3⟩
    -- The passive side sends the `<SYN,ACK>` it owes.
    obtain ⟨k, z, _, hz, hzr⟩ : ∃ k z, j0 + 1 ≤ k ∧ rb k = .sent z ∧ ReplyOk aB (pre rb k) z.seg .synAck := by
      rcases owed_answered hvb htimeB hrepB 0 (j0 + 1) [] .synAck [] (Nat.le_refl _) (by simpa using howed) with
        h | ⟨q0, hs, k, z, q', hk, hz, hr, hcov⟩ | ⟨_, j, y, _, received, complete⟩
      · exact h
      · rcases hs with rfl | ⟨_, _, j, y, _, hj, hen⟩
        · rcases hcov with rfl | hc
          · exact ⟨k, z, hk, hz, hr⟩
          · exact ⟨k, z, hk, hz, coalesces_synAck hc⟩
        · have hack := entersEstablished_ack hen
          rw [hno_ack_b j y hj] at hack
          cases hack
      · have ack := entersEstablished_ack complete.1
        rw [hno_ack_b j y received] at ack
        cases ack
    have hzsyn : z.seg.header.flags.syn = true := hzr.1
    -- The active side takes it strictly after its own `<SYN>`.
    obtain ⟨i1, y1, hi1, _, hy1seg, hlt_zy1⟩ := hba.fair k z hz
    obtain ⟨_, _, _, _, _, hf1, hf2, hf3, _⟩ := hba.taken i1 y1 hi1
    have hsyns1 := hsyns_before k z i1 y1 hz hzsyn hi1 hlt_zy1
    obtain ⟨hack, hrst, hak, _⟩ := hsynB k z hz hzsyn
    rw [← hy1seg] at hzsyn hack hrst hak
    have hroom1 := noSendRoom_false_of_true _ (tsUsedWith (ourTsOffered (pre ra i1)) y1.seg) _
      (hroomB i1 y1 hi1 hzsyn)
    exact hno ⟨i1, y1, hi1, (active_step hva (hnp_all i1) hlocA hsyns1 y1 hi1 ⟨hf1, hf2, hf3⟩ hroom1 (hechoA i1 y1 hi1) hzsyn hack hrst _ hissA hak).1⟩
  -- The first segment `ra` processes establishes the connection.
  classical
  let istar := Nat.find hex
  obtain ⟨ys, hys, hproc⟩ := Nat.find_spec hex
  have hnp : NoProcessed ra istar := fun m hm y hy hp => Nat.find_min hex hm ⟨y, hy, hp⟩
  obtain ⟨m, zs, hzs, _, hseg, hs1, hs2, hs3, hlt_zys⟩ := hba.taken istar ys hys
  have hsyn := processed_syn hva hnp ys hys hproc
  have hsyn' : zs.seg.header.flags.syn = true := by rw [← hseg]; exact hsyn
  have hsyns_star := hsyns_before m zs istar ys hzs hsyn' hys hlt_zys
  obtain ⟨hack, hrst, hak, _⟩ := hsynB m zs hzs hsyn'
  rw [← hseg] at hack hrst hak
  have hroom := noSendRoom_false_of_true _ (tsUsedWith (ourTsOffered (pre ra istar)) ys.seg) _
    (hroomB istar ys hys hsyn)
  exact ⟨istar + 1, (active_step hva hnp hlocA hsyns_star ys hys ⟨hs1, hs2, hs3⟩ hroom (hechoA istar ys hys) hsyn hack hrst _ hissA hak).2⟩

end TcpProtoSpec.Handshake
