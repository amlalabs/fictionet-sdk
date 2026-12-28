import TcpProtoSpec.SendStream.Part5

namespace TcpProtoSpec.SendStream

open TcpProtoSpec
open PrivateHelpers

/-! ## The send window once set, and our SYN's acknowledgment

RFC 9293 section 3.10.7.4, fifth check: "If SND.UNA =< SEG.ACK =< SND.NXT,
the send window should be updated". An ACK that acknowledges our SYN always
passes the update test, so it sets SND.WND.

* `sndStep_wnd_isSome`: once SND.WND is set, no event clears it.
* `synced_process_ack_range`: a segment the synchronized checks process
  carries an ACK, in [SND.UNA, SND.NXT] while MAX.SND.WND is 0.
* `synAcked_false_of_wnd_none`: with no window set, our SYN is not
  acknowledged.
* `iss_isSome_of_ourFinSeq`: a log with our FIN has its ISS chosen.
-/

section WndSet

/-- A segment the synchronized checks process (`SyncedActionOk`) carries an
ACK ("if the ACK bit is off, drop the segment and return", RFC 9293 §3.10.7.4);
with the RFC 5961 §5.2 ACK check, MAX.SND.WND uncapped and 0, its ACK
lies in [SND.UNA, SND.NXT], with SND.UNA as the check reads it ("All incoming segments whose ACK value doesn't
satisfy the above condition MUST be discarded and an ACK sent back"). -/
theorem synced_process_ack_range {cfg : LocalConfig} {a : Agreed} {p : List Event} {r : Rx}
    (hmit : cfg.rfc5961Ack = true) (hcap : cfg.maxSndWndCap = none)
    (hmw : (sndState a p).maxWnd = 0) (h : SyncedActionOk cfg a p r .process) :
    r.seg.header.flags.ack = true ∧
      le32 (ackCheckUna cfg a p) r.seg.header.ack = true ∧
      le32 r.seg.header.ack (sndState a p).nxt = true := by
  unfold SyncedActionOk at h
  dsimp only at h
  split at h
  · exfalso
    split at h
    · split at h
      · unfold ChallengeOk at h; rcases h with h | ⟨-, -, h⟩ <;> cases h
      · cases h
    · split at h <;> cases h
  · split at h
    · exfalso; unfold ChallengeOk at h; rcases h with h | ⟨-, -, h⟩ <;> cases h
    · split at h
      · exfalso; split at h <;> cases h
      split at h
      · exfalso; split at h <;> cases h
      · split at h
        · exfalso; cases h
        · rename_i hnack
          have hack : r.seg.header.flags.ack = true := by
            cases hb : r.seg.header.flags.ack
            · exact absurd hb hnack
            · rfl
          refine ⟨hack, ?_⟩
          split at h
          · cases h
          · have hg : ackReach cfg a p = 0 := by
              unfold ackReach
              simp only [hcap, Option.getD_none, hmw]
              split <;> simp
            rw [hmit, hg] at h
            have h0 : ackCheckUna cfg a p - UInt32.ofNat 0 = ackCheckUna cfg a p :=
              UInt32.sub_zero _
            by_cases hr : le32 (ackCheckUna cfg a p) r.seg.header.ack = true ∧
                le32 r.seg.header.ack (sndState a p).nxt = true
            · exact hr
            · exfalso
              have hrep : ackAction true (phase a p == .synReceived) (ackCheckUna cfg a p)
                  (sndState a p).nxt 0 r.seg.header.ack = .replyAck := by
                unfold ackAction
                rw [h0]
                exact ite_eq_left ⟨rfl, hr⟩
              rw [hrep] at h
              cases h

/-- A log with our FIN has its ISS chosen. -/
theorem iss_isSome_of_ourFinSeq {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    {f : UInt32} (h : ourFinSeq p = some f) : (sndState a p).iss.isSome = true :=
  ((sndOctetsInv_of_eventOk events).2.2.2.1 f h).1

/-- A log with our FIN has SND.NXT one past the FIN. -/
theorem nxt_eq_of_ourFinSeq {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    {f : UInt32} (h : ourFinSeq p = some f) : (sndState a p).nxt = f + 1 :=
  ((sndOctetsInv_of_eventOk events).2.2.2.1 f h).2.1

end WndSet

section Entries

variable {Message : Type} (a : Agreed)

theorem proj_snoc (l : List (Entry Message)) (e : Entry Message) :
    proj (l ++ [e]) = proj l ++ e.event?.toList := by
  cases e with
  | user t c => cases c <;> simp [proj, List.filterMap_append, Entry.event?]
  | _ => simp [proj, List.filterMap_append, Entry.event?]

theorem sentNew_snoc (l : List (Entry Message)) (e : Entry Message) :
    sentNew a (l ++ [e]) = sentNew a l + (match e with
      | .sent x _ => newOctets a (proj l) x.seg
      | _ => 0) := by
  unfold sentNew prefixes
  rw [EndpointSatisfiable.prefixesAux_append, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, List.nil_append]
  cases e <;> rfl

theorem sendStream_snoc (l : List (Entry Message)) (e : Entry Message) :
    sendStream (l ++ [e]) = sendStream l ++ (match e with
      | .user _ (.send d _ _) => d
      | _ => []) := by
  unfold sendStream
  rw [List.filterMap_append, List.flatten_append]
  cases e with
  | user t c => cases c <;> simp
  | _ => simp

end Entries

/-! ## Along an endpoint log -/

section Endpoint

variable {Message : Type} {a : Agreed} {net : Network} {cfg : LocalConfig}

theorem mem_prefixes_snoc {α : Type} {l : List α} {e : α} {pe : List α × α} (h : pe ∈ prefixes l) :
    pe ∈ prefixes (l ++ [e]) := by
  unfold prefixes at h ⊢
  rw [EndpointSatisfiable.prefixesAux_append]
  exact List.mem_append_left _ h

theorem iss_none_quiet {p : List Event} {e : Event} (h : (sndState a p).iss = none)
    (he : e.tx? = none) : (sndState a (p ++ [e])).iss = none := by
  rw [ZeroWindow.sndState_append]
  unfold sndStep
  cases e with
  | sent x => cases he
  | received r => simp [h]
  | _ => exact h

/-- **The log, offset by offset.** Along a correct endpoint log, before the
ISS nothing of the stream has gone out (`NoIss`), and after it SND.NXT,
SND.UNA, this side's FIN and the retransmission queue sit where `HasIss`
says, with `sentNew` new data octets sent. `V` is any property the log's
new data octets have, in the order they first went out. -/
theorem seqState (V : Nat → UInt8 → Prop) : ∀ tr : List (Entry Message), ShapeOk tr →
    (∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) →
    (∀ pe ∈ prefixes tr, match pe.2 with
      | .sent x _ => streamSend a (proj pe.1) x.seg = true → ∀ i < x.seg.data.length,
          sentBefore a (proj pe.1) (x.seg.firstDataSeq + UInt32.ofNat i) = false →
          V (sentNew a pe.1 + newIndex a (proj pe.1) x.seg i) (x.seg.data.getD i 0)
      | _ => True) →
    ((sndState a (proj tr)).iss = none ∧ NoIss a (proj tr) ∧ sentNew a tr = 0) ∨
    ∃ s U, (sndState a (proj tr)).iss = some s ∧ HasIss V a (proj tr) s (sentNew a tr) U := by
  refine snoc_induct ?_ ?_
  · intro _ _ _
    have h0 : (sndState a (proj ([] : List (Entry Message)))).iss = none := by
      simp [proj, sndState, withPrefix, withPrefixAux, SndState.init]
    exact Or.inl ⟨h0, noIss_inv (net := net) (cfg := cfg) _ (by simp [proj, withPrefix, withPrefixAux]) h0,
      by simp [sentNew, prefixes, prefixesAux]⟩
  · intro l en ih hshape hev hV
    have hshapeL : ShapeOk l := fun e he => hshape e (List.mem_append_left _ he)
    have hen := hshape en (by simp)
    have hVL := fun pe hm => hV pe (mem_prefixes_snoc hm)
    have hVlast := hV (l, en) (EndpointSatisfiable.mem_prefixes_last l en)
    rw [proj_snoc] at hev ⊢
    rw [sentNew_snoc]
    cases en with
    | sent x m =>
      simp only [Entry.event?, Option.toList_some] at hev ⊢
      obtain ⟨hevL, hev1⟩ := allOk_snoc hev
      have hsend : SendOk net cfg a (proj l) x := hev1.2.2.2.2.2.2
      simp only at hVlast
      rcases ih hshapeL hevL hVL with ⟨hiss0, hn, hN⟩ | ⟨s, U, hiss, hi⟩
      · rw [hN, Nat.zero_add]
        have hka : keepAliveForm (sndState a (proj l)) x.seg = false := by
          simp [keepAliveForm, hn.synAcked]
        rcases noIss_send hn hev1 with hrst | ⟨hsyn, hrst⟩ | ⟨hsyn, hrst, -, hdata, -⟩
        · have hz : newOctets a (proj l) x.seg = 0 := by simp [newOctets, streamSend, hrst]
          have hiss' : (sndState a (proj l ++ [.sent x])).iss = none := by
            rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hiss0]
          exact Or.inl ⟨hiss', noIss_inv _ hev hiss', hz⟩
        · right
          have hss : streamSend a (proj l) x.seg = true := by simp [streamSend, hrst, hka]
          obtain ⟨h1, h2⟩ := hasIss_first (V := V) hn hiss0 hsend hsyn hrst (fun i hi hsb => by
            have := hVlast hss i hi hsb
            rwa [hN] at this)
          exact ⟨_, 0, h1, h2⟩
        · have hz : newOctets a (proj l) x.seg = 0 := by unfold newOctets; simp [hdata]
          have hiss' : (sndState a (proj l ++ [.sent x])).iss = none := by
            rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hiss0, hka, Segment.isSyn, hsyn]
          exact Or.inl ⟨hiss', noIss_inv _ hev hiss', hz⟩
      · right
        have hsa := synAcked_peerSyn (proj l) hevL
        refine ⟨s, U, iss_stays (proj l) (.sent x) hiss, ?_⟩
        by_cases hskip : (x.seg.header.flags.rst || keepAliveForm (sndState a (proj l)) x.seg) = true
        · exact hasIss_skip hi hskip
        · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hskip
          have hss : streamSend a (proj l) x.seg = true := by simp [streamSend, hskip.1, hskip.2]
          exact hasIss_stream hi hiss hsa hsend hskip.1 hskip.2 (hVlast hss)
    | received r m =>
      simp only [Entry.event?, Option.toList_some, Nat.add_zero] at hev ⊢
      obtain ⟨hevL, -⟩ := allOk_snoc hev
      rcases ih hshapeL hevL hVL with ⟨hiss0, hn, hN⟩ | ⟨s, U, hiss, hi⟩
      · have hiss' := iss_none_quiet (e := .received r) hiss0 rfl
        exact Or.inl ⟨hiss', noIss_inv _ hev hiss', hN⟩
      · obtain ⟨U', hi'⟩ := hasIss_received (r := r) hi hiss (sndShift_le _ hevL)
        exact Or.inr ⟨s, U', iss_stays (proj l) _ hiss, hi'⟩
    | wire e =>
      simp only [Entry.event?, Option.toList_some, Nat.add_zero] at hev ⊢
      have htx : e.tx? = none := by cases e <;> first | rfl | exact False.elim hen
      have hrx : e.rx? = none := by cases e <;> first | rfl | exact False.elim hen
      obtain ⟨hevL, -⟩ := allOk_snoc hev
      rcases ih hshapeL hevL hVL with ⟨hiss0, hn, hN⟩ | ⟨s, U, hiss, hi⟩
      · have hiss' := iss_none_quiet hiss0 htx
        exact Or.inl ⟨hiss', noIss_inv _ hev hiss', hN⟩
      · exact Or.inr ⟨s, U, iss_stays (proj l) _ hiss, hasIss_other hi htx hrx⟩
    | user t uc =>
      cases uc with
      | close =>
        simp only [Entry.event?, Option.toList_some, Nat.add_zero] at hev ⊢
        obtain ⟨hevL, -⟩ := allOk_snoc hev
        rcases ih hshapeL hevL hVL with ⟨hiss0, hn, hN⟩ | ⟨s, U, hiss, hi⟩
        · have hiss' := iss_none_quiet (e := .closeRequested t) hiss0 rfl
          exact Or.inl ⟨hiss', noIss_inv _ hev hiss', hN⟩
        · exact Or.inr ⟨s, U, iss_stays (proj l) _ hiss, hasIss_other hi rfl rfl⟩
      | _ =>
        simp only [Entry.event?, Option.toList_none, List.append_nil, Nat.add_zero] at hev ⊢
        exact ih hshapeL hev hVL
    | _ =>
      simp only [Entry.event?, Option.toList_none, List.append_nil, Nat.add_zero] at hev ⊢
      exact ih hshapeL hev hVL

/-- An entry of `prefixes` splits the log there. -/
theorem prefixes_split {α : Type} {tr q : List α} {e : α} (h : (q, e) ∈ prefixes tr) :
    ∃ rest, tr = q ++ e :: rest := by
  suffices H : ∀ (acc l : List α), (q, e) ∈ prefixesAux acc l → ∃ rest, acc ++ l = q ++ e :: rest from
    by simpa using H [] tr h
  intro acc l
  induction l generalizing acc with
  | nil => intro h; simp [prefixesAux] at h
  | cons x r ih =>
    intro h
    simp only [prefixesAux, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨r, rfl⟩
    · obtain ⟨rest, hr⟩ := ih (acc ++ [x]) h
      exact ⟨rest, by simpa using hr⟩

theorem prefixes_append {α : Type} (l m : List α) {pe : List α × α} (h : pe ∈ prefixes l) :
    pe ∈ prefixes (l ++ m) := by
  refine snoc_induct (P := fun m => pe ∈ prefixes (l ++ m)) (by simpa using h) ?_ m
  intro m e ih
  rw [← List.append_assoc]
  exact mem_prefixes_snoc ih

theorem withPrefix_append_mem {l m : List Event} {pe : List Event × Event} (h : pe ∈ withPrefix l) :
    pe ∈ withPrefix (l ++ m) := by
  unfold withPrefix at h ⊢
  rw [Progress.withPrefixAux_append_list]
  exact List.mem_append_left _ h

theorem proj_append (l m : List (Entry Message)) : proj (l ++ m) = proj l ++ proj m := by
  simp [proj, List.filterMap_append]

theorem sendStream_append (l m : List (Entry Message)) : sendStream (l ++ m) = sendStream l ++ sendStream m := by
  simp [sendStream, List.filterMap_append]

/-- Two retained octets of the queue at the same position are the same
octet of the stream. -/
theorem hasIss_same {V : Nat → UInt8 → Prop} {p : List Event} {s : UInt32} {N U : Nat}
    (hi : HasIss V a p s N U) {h₁ h₂ : SentOctet} (h1 : h₁ ∈ sentOctets a p) (h2 : h₂ ∈ sentOctets a p)
    (he : h₁.seq = h₂.seq) : ∃ m, h₁.seq = s + UInt32.ofNat (1 + m) ∧ V m h₁.value ∧ V m h₂.value := by
  obtain ⟨m1, k1, s1, n1, -, -, -, u1, b1, v1⟩ := hi.octets h₁ h1
  obtain ⟨m2, k2, s2, n2, -, -, -, u2, b2, v2⟩ := hi.octets h₂ h2
  have hspan := hi.span
  rw [s1, s2] at he
  have : 1 + m1 = 1 + m2 := by
    rcases Nat.le_total (1 + m1) (1 + m2) with h | h
    · exact pos_inj s he h (by omega)
    · exact (pos_inj s he.symm h (by omega)).symm
  refine ⟨m1, s1, v1, ?_⟩
  rw [show m1 = m2 by omega]; exact v2

/-- **SND.NXT counts the stream.** Along a correct endpoint log, once ISS
is chosen, SND.NXT is ISS + 1 plus the new data octets the log sent
(`sentNew`), plus one once this side's FIN went out, and that FIN sits at
ISS + 1 + `sentNew`. RFC 9293 §3.10.1: "Set SND.UNA to ISS, SND.NXT to
ISS+1" (RFC 9293 §3.10.1); RFC 9293 §3.4.3: "each segment is bound to as many consecutive sequence
numbers as there are octets of data and SYN or FIN flags in the segment". -/
theorem nxt_sentNew {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {tr : List (Entry Message)} (hshape : ShapeOk tr)
    (hv : ValidTrace cfgOf secret net tolPpm a (proj tr)) {s : UInt32}
    (hiss : (sndState a (proj tr)).iss = some s) :
    (sndState a (proj tr)).nxt =
      s + 1 + UInt32.ofNat (sentNew a tr) + UInt32.ofNat (ourFinSeq (proj tr)).isSome.toNat ∧
    ∀ f, ourFinSeq (proj tr) = some f → f = s + 1 + UInt32.ofNat (sentNew a tr) := by
  rcases seqState (fun _ _ => True) tr hshape hv.2.2.2.2.2.2.2.2.2.2.2 (fun pe _ => by
      cases pe.2 <;> simp) with ⟨h, -⟩ | ⟨s', U, hs', hi⟩
  · rw [hiss] at h; cases h
  · rw [hiss] at hs'
    cases hs'
    exact ⟨by rw [hi.nxt, pos_one, pos_add], fun f hf => by rw [hi.fin f hf, pos_one]⟩

/-- **The stream on the wire.** In a correct endpoint log whose new data
octets are the application's (`SendDataOk`), every data octet of every
segment of the stream this side sent, retransmissions included, sits at
sequence number ISS + 1 + m and is octet m of what the application gave
SEND (RFC 9293 §3.4: "the first data octet immediately following the
header is the lowest numbered, and the following octets are numbered
consecutively"; §3.9.1.2). -/
theorem sent_octets {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {tr : List (Entry Message)} (hshape : ShapeOk tr)
    (hv : ValidTrace cfgOf secret net tolPpm a (proj tr)) (hsd : SendDataOk a tr) {s : UInt32}
    (hiss : (sndState a (proj tr)).iss = some s) :
    ∀ pe ∈ prefixes tr, match pe.2 with
      | .sent x _ => streamSend a (proj pe.1) x.seg = true → ∀ i < x.seg.data.length,
          ∃ m, x.seg.firstDataSeq + UInt32.ofNat i = s + 1 + UInt32.ofNat m ∧
            (sendStream tr)[m]? = some (x.seg.data.getD i 0)
      | _ => True := by
  have hevAll := hv.2.2.2.2.2.2.2.2.2.2.2
  let V : Nat → UInt8 → Prop := fun m v => (sendStream tr)[m]? = some v
  have hVall : ∀ pe ∈ prefixes tr, match pe.2 with
      | .sent x _ => streamSend a (proj pe.1) x.seg = true → ∀ i < x.seg.data.length,
          sentBefore a (proj pe.1) (x.seg.firstDataSeq + UInt32.ofNat i) = false →
          V (sentNew a pe.1 + newIndex a (proj pe.1) x.seg i) (x.seg.data.getD i 0)
      | _ => True := by
    intro pe hpe
    have hd := hsd pe hpe
    obtain ⟨rest, hrest⟩ := prefixes_split hpe
    cases he : pe.2 with
    | sent x m =>
      rw [he] at hd
      simp only at hd ⊢
      intro hss i hi hsb
      have := hd hss i hi hsb
      show (sendStream tr)[_]? = _
      rw [hrest, he, sendStream_append, List.getElem?_append_left]
      · exact this
      · exact (List.getElem?_eq_some_iff.1 this).1
    | _ => trivial
  intro pe hpe
  obtain ⟨rest, hrest⟩ := prefixes_split hpe
  cases he : pe.2 with
  | sent x m =>
    simp only
    intro hss i hi
    rw [he] at hrest
    -- the log up to and with this segment
    have hq' : tr = (pe.1 ++ [.sent x m]) ++ rest := by rw [hrest]; simp
    have hshape' : ShapeOk (pe.1 ++ [.sent x m]) := fun e he' => hshape e (by rw [hq']; exact List.mem_append_left _ he')
    have hev' : ∀ q ∈ withPrefix (proj (pe.1 ++ [.sent x m])), EventOk net (cfgOf secret) a q :=
      fun q hq => hevAll q (by rw [hq', proj_append]; exact withPrefix_append_mem hq)
    have hV' := fun q hq => hVall q (by rw [hq']; exact prefixes_append _ _ hq)
    have hshapeq : ShapeOk pe.1 := fun e he' => hshape' e (List.mem_append_left _ he')
    have hevq : ∀ q ∈ withPrefix (proj pe.1), EventOk net (cfgOf secret) a q :=
      fun q hq => hev' q (by rw [proj_append]; exact withPrefix_append_mem hq)
    have hVq := fun q hq => hV' q (prefixes_append _ _ hq)
    have hprojq : proj (pe.1 ++ [.sent x m]) = proj pe.1 ++ [.sent x] := by
      rw [proj_snoc]; rfl
    rw [hprojq] at hev'
    have hev1 := (allOk_snoc hev').2
    have hsend : SendOk net (cfgOf secret) a (proj pe.1) x := hev1.2.2.2.2.2.2
    -- ISS stays once chosen
    have hissFinal : ∀ s', (sndState a (proj pe.1 ++ [.sent x])).iss = some s' → s' = s := by
      intro s' hs'
      have hle : ∀ more, (sndState a (proj pe.1 ++ [.sent x] ++ more)).iss = some s' := by
        refine snoc_induct (by simpa using hs') ?_
        intro more e ih
        rw [← List.append_assoc]; exact iss_stays _ _ ih
      have := hle (proj rest)
      rw [← hprojq, ← proj_append, ← hq', hiss] at this
      exact (Option.some.inj this).symm
    have hss' : streamSend a (proj pe.1) x.seg = true := hss
    have hka : keepAliveForm (sndState a (proj pe.1)) x.seg = false := by
      simp [streamSend] at hss'; exact hss'.2
    have hrst : x.seg.header.flags.rst = false := by
      simp [streamSend] at hss'; exact hss'.1
    have hrules := hsend.2.1
    rcases seqState V pe.1 hshapeq hevq hVq with ⟨hiss0, hn, hN⟩ | ⟨s', U, hiss', hi'⟩
    · -- before the ISS: this is the first SYN, its data the first octets of the stream
      rcases noIss_send hn hev1 with h | ⟨hsyn, -⟩ | ⟨-, -, -, hdata, -⟩
      · rw [h] at hrst; cases hrst
      · have hissx : (sndState a (proj pe.1 ++ [.sent x])).iss = some x.seg.header.seq := by
          rw [ZeroWindow.sndState_append]; unfold sndStep; simp [hrst, hka, hiss0, Segment.isSyn, hsyn]
        have hs := hissFinal _ hissx
        have hsb : ∀ y, sentBefore a (proj pe.1) y = false := by intro y; simp [sentBefore, hn.octets]
        have hP : ∀ j < x.seg.data.length, (!sentBefore a (proj pe.1) (x.seg.firstDataSeq + UInt32.ofNat j)) =
            decide (0 ≤ j) := by intro j _; simp [hsb]
        have hidx : newIndex a (proj pe.1) x.seg i = i := by
          unfold newIndex; rw [count_new hP i (by omega)]; rfl
        have hVi := (hV' (pe.1, .sent x m) (EndpointSatisfiable.mem_prefixes_last _ _)) hss i hi (hsb _)
        rw [hN, hidx, Nat.zero_add] at hVi
        refine ⟨i, ?_, hVi⟩
        simp [Segment.firstDataSeq, hsyn, hs]
      · rw [hdata] at hi; cases hi
    · -- after it: the octet is in the queue, where `HasIss` places it
      have hs : s' = s := hissFinal s' (iss_stays _ _ hiss')
      subst hs
      rcases seqState V (pe.1 ++ [.sent x m]) hshape' (by rw [hprojq]; exact hev') hV' with
        ⟨h0, -⟩ | ⟨s2, U2, hiss2, hi2⟩
      · rw [hprojq, iss_stays _ _ hiss'] at h0; cases h0
      · rw [hprojq, iss_stays _ _ hiss'] at hiss2
        cases hiss2
        rw [hprojq] at hi2
        have hO' : sentOctets a (proj pe.1 ++ [.sent x]) = (List.range x.seg.data.length).foldl
            (octetStep x (match peerAckWindow a (proj pe.1) with
              | none => false
              | some (ak, w) => (List.range x.seg.data.length).all
                  (fun i => inRange32 ak w (x.seg.firstDataSeq + UInt32.ofNat i)))) (sentOctets a (proj pe.1)) := by
          rw [sentOctets_sent, hrst, hka]; rfl
        obtain ⟨h', hm, hseq, hval⟩ := octetStep_fold_mem x _ (sentOctets a (proj pe.1)) _ i hi
        rw [← hO'] at hm
        obtain ⟨m', kU, hsm, -, -, -, -, -, -, hVm⟩ := hi2.octets h' hm
        refine ⟨m', by rw [← hseq, hsm, pos_one], ?_⟩
        rcases hval with ⟨j, hj, hyj, hvj⟩ | ⟨h, hO, hhs, hvh⟩
        · have hji : j = i := by
            have hlen := data_le hsend
            have := congrArg UInt32.toNat hyj
            rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at this
            have hb := x.seg.firstDataSeq.toNat_lt
            omega
          rw [hji] at hvj
          rw [← hvj]; exact hVm
        · -- a retransmitted octet repeats the octet first sent there (`SendSequenceOk`)
          have hseqok := hrules.1
          unfold SendSequenceOk at hseqok
          simp only [hka, Bool.false_eq_true, ↓reduceIte] at hseqok
          have hd := ((hseqok hrst).2.1 i hi).1
          cases hf : (sentOctets a (proj pe.1)).find? (fun g => g.seq == x.seg.firstDataSeq + UInt32.ofNat i) with
          | none => exact absurd (List.find?_eq_none.1 hf h hO) (by simp [hhs])
          | some h0 =>
            rw [hf] at hd
            simp only at hd
            have hh0 := List.mem_of_find?_eq_some hf
            have hh0s : h0.seq = x.seg.firstDataSeq + UInt32.ofNat i := by
              have := List.find?_some hf; simpa using this
            obtain ⟨m1, -, v1, v2⟩ := hasIss_same hi' hO hh0 (by rw [hhs, hh0s])
            have : h.value = h0.value := by
              simp only [V] at v1 v2
              rw [v1] at v2; exact Option.some.inj v2
            rw [hd, ← this, ← hvh]
            exact hVm
  | _ => trivial

/-- A segment taken (accepted and processed) is not an <RST>: RFC 9293
§3.10.7.3, an RST in SYN-SENT resets or is dropped; §3.10.7.4, second
check, an RST resets, challenges or is dropped. -/
theorem taken_not_rst {cfg : LocalConfig} {p : List Event} {x : Rx} (h : RecvOk net cfg a p x)
    (ht : x.taken = true) : x.seg.header.flags.rst = false := by
  have hp : x.d.action = .process := by
    simp only [Rx.taken, Bool.and_eq_true, beq_iff_eq] at ht; exact ht.2
  have hact := h.2.2.2.2.2.2.2.1
  cases hr : x.seg.header.flags.rst
  · rfl
  · exfalso
    split at hact
    · rw [hp] at hact; cases hact
    · unfold ActionOk at hact
      simp only [hr, Bool.and_true] at hact
      split at hact
      · rw [hp] at hact; cases hact
      · split at hact
        · simp only [↓reduceIte, hp] at hact
          split at hact <;> cases hact
        · split at hact
          · split at hact <;> rw [hp] at hact <;> cases hact
          · split at hact
            · split at hact <;> rw [hp] at hact <;> cases hact
            · simp only [↓reduceIte] at hact
              split at hact <;> rw [hp] at hact <;> cases hact
        all_goals
          rcases hact with ⟨-, -, h2, -⟩ | hact
          · exact absurd h2 (by simp)
          · have hs : ∀ act, SyncedActionOk cfg a p x act → act ≠ .process := by
              intro act hs he
              subst he
              unfold SyncedActionOk at hs
              simp only [hr, ↓reduceIte] at hs
              split at hs
              · split at hs
                · unfold ChallengeOk at hs; rcases hs with hs | ⟨-, -, hs⟩ <;> cases hs
                · cases hs
              · split at hs <;> cases hs
            split at hact
            · rw [hp] at hact; split at hact <;> cases hact
            · split at hact
              · rw [hp] at hact; cases hact
              · split at hact
                · exact hs _ hact hp
                · split at hact
                  · exact hs _ hact hp
                  · split at hact
                    · exact hs _ hact hp
                    · rcases hact with hact | ⟨-, hrf, -⟩ | ⟨-, -, -, hact⟩
                      · rw [hp] at hact; cases hact
                      · cases hrf
                      · exact hs _ hact.1 hp

/-- Every SYN segment this side sent carries the ISS (§3.10.1, §3.10.7.2:
"<SEQ=ISS><CTL=SYN>", "<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>"). -/
theorem syn_seq_iss : ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) →
    ∀ x ∈ txs p, x.seg.header.flags.syn = true → (sndState a p).iss = some x.seg.header.seq := by
  refine snoc_induct (fun _ x hx => by simp [txs] at hx) ?_
  intro p e ih hall x hx hsyn
  obtain ⟨hpre, hev⟩ := allOk_snoc hall
  rw [Handshake.txs_snoc] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact iss_stays p e (ih hpre x hx hsyn)
  · cases e with
    | sent y =>
      simp only [Event.tx?, Option.toList_some, List.mem_singleton] at hx
      subst hx
      have hrules := hev.sent_rules
      have hrst := syn_no_rst hrules hsyn
      have hka : keepAliveForm (sndState a p) x.seg = false := by simp [keepAliveForm, hsyn]
      rw [ZeroWindow.sndState_append]
      unfold sndStep
      simp only [hrst, hka, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      cases hi : (sndState a p).iss with
      | none => simp [Segment.isSyn, hsyn]
      | some i =>
        have := (hrules.2.2.2.1) hsyn i hi
        simp [this]
    | _ => simp [Event.tx?] at hx

/-- In a valid send history each local SYN has the same wire sequence. The
committed repeated SYN,ACK is therefore determined by its flags, whether the
SYN is still unacknowledged, and the earlier physical SYN,ACK. -/
theorem repeatsOutstandingSynAck_iff {p : List Event} {tx : Tx}
    (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (rules : SendRules net cfg a p tx) :
    repeatsOutstandingSynAck a p tx.seg = true ↔ tx.seg.isSynAck = true ∧
      (sndState a p).synAcked = false ∧ (ourSyns p).any (·.isSynAck) = true := by
  simp only [repeatsOutstandingSynAck, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    beq_iff_eq, and_assoc]
  refine ⟨fun ⟨wire, unacked, prev, member, ack, _⟩ => ⟨wire, unacked, prev, member, ack⟩, ?_⟩
  rintro ⟨wire, unacked, prev, member, ack⟩
  refine ⟨wire, unacked, prev, member, ack, ?_⟩
  obtain ⟨listed, syn⟩ := List.mem_filter.mp member
  obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp listed
  have nowSyn := (Bool.and_eq_true_iff.mp wire).1
  have oldAt := syn_seq_iss p valid old oldMem syn
  exact (rules.2.2.2.1 nowSyn old.seg.header.seq oldAt).symm

/-- A segment in the protocol log of an endpoint log whose segments are
entered with their values was sent at an entry `.sent`. -/
theorem txs_entry {tr : List (Entry Message)} (hshape : ShapeOk tr) {x : Tx} (hx : x ∈ txs (proj tr)) :
    ∃ q m, (q, Entry.sent x m) ∈ prefixes tr := by
  revert hshape hx
  refine snoc_induct (P := fun tr => ShapeOk tr → x ∈ txs (proj tr) → ∃ q m, (q, Entry.sent x m) ∈ prefixes tr)
    (fun _ hx => by simp [proj, txs] at hx) ?_ tr
  intro l e ih hshape hx
  have hshapeL : ShapeOk l := fun e' he => hshape e' (List.mem_append_left _ he)
  rw [proj_snoc] at hx
  simp only [txs, List.filterMap_append, List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨q, m, hq⟩ := ih hshapeL hx
    exact ⟨q, m, mem_prefixes_snoc hq⟩
  · have hen := hshape e (by simp)
    cases e with
    | sent y m =>
      simp only [Entry.event?, Option.toList_some, List.filterMap_cons, Event.tx?, List.filterMap_nil,
        List.mem_singleton] at hx
      subst hx
      exact ⟨l, m, EndpointSatisfiable.mem_prefixes_last l _⟩
    | wire ev => cases ev <;> simp_all [Entry.event?, Event.tx?]
    | user _ uc => cases uc <;> simp [Entry.event?, Event.tx?] at hx
    | _ => simp [Entry.event?, Event.tx?] at hx

end Endpoint

theorem sndStep_synAcked_mono (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : st.synAcked = true) : (sndStep a st pe).synAcked = true := by
  unfold sndStep
  cases pe.2 with
  | sent t =>
    dsimp only
    split
    · exact h
    · cases st.iss with
      | none => by_cases hsyn : t.seg.isSyn <;> simp [hsyn, h]
      | some _ => exact h
  | received r =>
    dsimp only
    split
    · simp [h]
    · split <;> exact h
  | _ => exact h

theorem sndState_synAcked_append (a : Agreed) (p q : List Event)
    (h : (sndState a p).synAcked = true) : (sndState a (p ++ q)).synAcked = true := by
  induction q using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton init e ih =>
    rw [← List.append_assoc]
    rw [ZeroWindow.sndState_append]
    exact sndStep_synAcked_mono a (sndState a (p ++ init)) (p ++ init, e) ih

/-- After the peer's SYN is taken and the local SYN is acknowledged,
both facts hold in every extension of the log. -/
theorem established_append (a : Agreed) (p q : List Event) (h : established a p = true) :
    established a (p ++ q) = true := by
  obtain ⟨peer, acked⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ps, found⟩ := Option.isSome_iff_exists.mp peer
  exact Bool.and_eq_true_iff.mpr ⟨Option.isSome_iff_exists.mpr ⟨ps, Handshake.peerSyn_append found q⟩,
    sndState_synAcked_append a p q acked⟩


private theorem sndStep_syn_una (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : ∀ iss, st.iss = some iss → st.synAcked = false → st.una = iss) :
    ∀ iss, (sndStep a st pe).iss = some iss →
      (sndStep a st pe).synAcked = false → (sndStep a st pe).una = iss := by
  unfold sndStep
  cases pe.2 with
  | sent x =>
    dsimp only
    split
    · exact h
    · cases hi : st.iss with
      | none =>
        dsimp only
        split
        · intro iss he _
          cases Option.some.inj he
          rfl
        · intro iss he _
          rw [hi] at he
          cases he
      | some old => simpa only [hi] using h
  | received r =>
    dsimp only
    split
    · intro iss hi hs
      change st.iss = some iss at hi
      have hf := Bool.or_eq_false_iff.mp hs
      have hu := h iss hi hf.1
      have ha : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = false := by
        simpa only [hi, hu, beq_self_eq_true, Bool.true_and] using hf.2
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact hu
    · split <;> exact h
  | _ => exact h

/-- Until the local SYN is acknowledged, UNA is still its initial sequence. -/
theorem sndState_una_of_syn_unacked (a : Agreed) (p : List Event) :
    ∀ iss, (sndState a p).iss = some iss →
      (sndState a p).synAcked = false → (sndState a p).una = iss := by
  induction p using List.reverseRecOn with
  | nil => intro iss hi _; cases hi
  | append_singleton init e ih =>
    rw [ZeroWindow.sndState_append]
    exact sndStep_syn_una a (sndState a init) (init, e) ih

/-- A prefix cannot have acknowledged the local SYN when the full log has not. -/
theorem sndState_syn_unacked_take (a : Agreed) (tr : List (Entry Message))
    (hsyn : (sndState a (proj tr)).synAcked = false) (k : Nat) :
    (sndState a (proj (tr.take k))).synAcked = false := by
  cases hp : (sndState a (proj (tr.take k))).synAcked with
  | false => rfl
  | true =>
    have hm := sndState_synAcked_append a (proj (tr.take k)) (proj (tr.drop k)) hp
    rw [← proj_append, List.take_append_drop, hsyn] at hm
    cases hm

/-- Before the local SYN is acknowledged, a peer window update cannot
restart its retransmission clock. Its stall time is exactly its first send. -/
theorem stalledSince_eq_transmissions_of_syn_unacked (a : Agreed)
    (tr : List (Entry Message)) (y : UInt32)
    (hsyn : (sndState a (proj tr)).synAcked = false) :
    stalledSince a tr y = (transmissions a tr y).2 := by
  apply stalledSince_eq_transmissions_of_no_una_advance
  intro i r m hi _
  have hb := sndState_syn_unacked_take a tr hsyn i
  have ha := sndState_syn_unacked_take a tr hsyn (i + 1)
  have he : proj (tr.take (i + 1)) = proj (tr.take i) ++ [.received r] := by
    rw [List.take_add_one, hi, proj_append]
    rfl
  refine ⟨?_, fun _ _ => by simp [zeroWindowRegime, hb, ha]⟩
  cases hiss : (sndState a (proj (tr.take i))).iss with
  | none =>
    rw [he, ZeroWindow.sndState_append]
    simp [sndStep, hiss]
  | some iss =>
    have hi' : (sndState a (proj (tr.take (i + 1)))).iss = some iss := by
      rw [he]
      exact iss_stays _ _ hiss
    rw [sndState_una_of_syn_unacked a _ iss hiss hb,
      sndState_una_of_syn_unacked a _ iss hi' ha]

end TcpProtoSpec.SendStream
