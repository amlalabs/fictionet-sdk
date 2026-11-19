import TlsReadSequence
import TlsGrammarPrefix
import TlsReceiveFrames

/-! # The read sequence numbers of the receive frames

`Tls.ReadRunOk` (RFC 8446 section 5.3) asks of the records a receiver
read, in order: record `i` is read at the sequence number equal to the
number of earlier records deprotected under the same key. This file proves
that for the frames of a labeled run (`LabeledRun.frames`), with the
sequence number the engine read each record at (`LabeledRun.readCtx`,
`readTraffic`).

The invariant is per key generation and covers every held read slot, not
only the one in use (`SeqInv`): the key of each protocol name a state holds
has the sequence number equal to the count of frames deprotected under that
name; a name the state does not hold has no such frame or can never be held
again (`NameGone`). A key installed fresh starts at zero (`commit_slots`);
a deprotected record advances exactly the slot it was read with
(`bumpRead`), which is the server's early slot while it reads accepted
0-RTT (`EarlyReadKept`); every other step keeps the numbers (`SeqOut`). -/

namespace TlsEngine

noncomputable section

open Classical

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- The records among `rs` deprotected under the key named `t`. -/
def acceptedCount (rs : List Tls.ReadRec) (t : Tls.TrafficKey) : Nat :=
  (rs.filter fun y => y.deprotected && y.ctx.readKey == t).length

theorem acceptedCount_append (rs : List Tls.ReadRec) (x : Tls.ReadRec) (t : Tls.TrafficKey) :
    acceptedCount (rs ++ [x]) t =
      acceptedCount rs t + if x.deprotected = true ∧ x.ctx.readKey = t then 1 else 0 := by
  unfold acceptedCount
  rw [List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases h1 : x.deprotected = true <;> by_cases h2 : x.ctx.readKey = t <;> simp [h1, h2]

/-! ## The read key a state reads with -/

theorem readTraffic_early {c : State}
    (cond : cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false) :
    readTraffic cfg c = c.earlyRead.getD c.read := by
  simp [readTraffic, cond]

theorem readTraffic_main {c : State}
    (cond : ¬ (cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false)) :
    readTraffic cfg c = c.read := by
  simp [readTraffic, cond]

/-- The key `readTraffic` picks is the held key of its own name. -/
theorem readTraffic_held {c : State} (shape : ReadShape cfg c)
    (prot : (readTraffic cfg c).epoch ≠ .plaintext) (u : Nat) :
    nameKey c u (trafficName (readTraffic cfg c) u) = some (readTraffic cfg c) := by
  obtain ⟨e1, e2, -⟩ := shape
  have main : c.read.epoch ≠ .plaintext → nameKey c u (trafficName c.read u) = some c.read := by
    intro p
    cases h : c.read.epoch with
    | plaintext => exact absurd h p
    | early => exact absurd h e2
    | handshake => simp [trafficName, nameKey, h]
    | application tag => simp [trafficName, nameKey, h, IsApp]
  by_cases cond : cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false
  · rw [readTraffic_early cond] at prot ⊢
    cases he : c.earlyRead with
    | none => rw [he] at prot; exact main prot
    | some e =>
      have ee : e.epoch = .early := e1 e (by simp [he])
      simp [trafficName, ee, nameKey, he]
  · rw [readTraffic_main cond] at prot ⊢
    exact main prot

/-- An unprotected `readTraffic` is the ordinary read key. -/
theorem readTraffic_plain {c : State} (shape : ReadShape cfg c)
    (plain : (readTraffic cfg c).epoch = .plaintext) : readTraffic cfg c = c.read := by
  by_cases cond : cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false
  · rw [readTraffic_early cond] at plain ⊢
    cases he : c.earlyRead with
    | none => rfl
    | some e =>
      have ee : e.epoch = .early := shape.1 e (by simp [he])
      rw [he] at plain
      simp [ee] at plain
  · exact readTraffic_main cond

/-! ## A deprotected record advances the key it was read with -/

theorem bump_read_sequence {t : Traffic} (h : t.epoch ≠ .plaintext) :
    (bump t).sequence = t.sequence + 1 := by
  simp [bump, h]

/-- RFC 8446 section 5.3: `bumpRead` advances the sequence number of
exactly the read key of `readTraffic`'s name, given that a server reading
accepted early data holds the early key (`EarlyReadKept`). -/
theorem bumpRead_nameKey {c : State} (shape : ReadShape cfg c)
    (early : cfg.side = .server → c.earlyAccepted = true → c.earlyEnded = false →
      c.earlyRead.isSome)
    (prot : (readTraffic cfg c).epoch ≠ .plaintext) (u : Nat) (t : Tls.TrafficKey) :
    ((nameKey (bumpRead cfg { c with earlySkipEnded := true }) u t).map Traffic.sequence).getD 0 =
      ((nameKey c u t).map Traffic.sequence).getD 0 +
        if t = trafficName (readTraffic cfg c) u then 1 else 0 := by
  obtain ⟨e1, e2, -⟩ := shape
  by_cases cond : cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (early cond.1 cond.2.1 cond.2.2)
    have ee : e.epoch = .early := e1 e (by simp [he])
    have pe : e.epoch ≠ .plaintext := by rw [ee]; simp
    have rt : readTraffic cfg c = e := by rw [readTraffic_early cond, he]; rfl
    have rb : (bumpRead cfg { c with earlySkipEnded := true }).earlyRead = some (bump e) ∧
        (bumpRead cfg { c with earlySkipEnded := true }).read = c.read := by
      simp [bumpRead, cond, he]
    rw [rt, nameKey_congr (c := { c with earlyRead := some (bump e) }) rb.2 rb.1]
    cases t <;> simp [nameKey, he, trafficName, ee, bump_read_sequence pe]
  · have rt := readTraffic_main cond
    have rb : (bumpRead cfg { c with earlySkipEnded := true }).earlyRead = c.earlyRead ∧
        (bumpRead cfg { c with earlySkipEnded := true }).read = bump c.read := by
      simp only [bumpRead]
      simp [cond]
    rw [rt] at prot ⊢
    rw [nameKey_congr (c := { c with read := bump c.read }) rb.2 rb.1]
    have be := bump_epoch c.read
    have bs := bump_read_sequence prot
    cases hr : c.read.epoch with
    | plaintext => exact absurd hr prot
    | early => exact absurd hr e2
    | handshake =>
      cases t <;> simp [nameKey, trafficName, hr, be, bs, IsApp]
    | application tag =>
      cases t with
      | application v =>
        by_cases uv : u = v
        · subst uv; simp [nameKey, trafficName, hr, be, bs, IsApp]
        · simp [nameKey, trafficName, hr, be, IsApp, uv, Ne.symm uv]
      | _ => simp [nameKey, trafficName, hr, be]

/-! ## Counting over one step -/

/-- One step against a count of deprotected records per name: if the step
moves each held key's sequence number by `adv` of its name, and the count
grows by `adv` too, the invariant carries over. -/
theorem count_step {c d : State} {u δ : Nat} {cnt cnt' adv : Tls.TrafficKey → Nat}
    (inv : ReadInv cfg c) (out : ReadOut cfg c d (0 < δ))
    (move : ∀ t tr', nameKey d (u + δ) t = some tr' →
      tr'.sequence = ((nameKey c u t).map Traffic.sequence).getD 0 + adv t)
    (advHeld : ∀ t, 0 < adv t → (nameKey c u t).isSome)
    (cntEq : ∀ t, cnt' t = cnt t + adv t)
    (held : ∀ t tr, nameKey c u t = some tr → tr.sequence = cnt t)
    (gone : ∀ t, nameKey c u t = none → cnt t = 0 ∨ NameGone c u t) :
    (∀ t tr', nameKey d (u + δ) t = some tr' → tr'.sequence = cnt' t) ∧
      (∀ t, nameKey d (u + δ) t = none → cnt' t = 0 ∨ NameGone d (u + δ) t) := by
  have invD := out.inv inv
  have zero : ∀ t, nameKey c u t = none → adv t = 0 := fun t hn => by
    by_contra pos
    have := advHeld t (by omega)
    rw [hn] at this
    cases this
  refine ⟨fun t tr' hd => ?_, fun t hd => ?_⟩
  · rw [move t tr' hd, cntEq]
    cases hc : nameKey c u t with
    | some tr => simp [held t tr hc]
    | none =>
      rcases gone t hc with z | g
      · simp [z, zero t hc]
      · rw [invD.gone ((out.key inv u t).2.2 g)] at hd
        cases hd
  · rw [cntEq]
    cases hc : nameKey c u t with
    | some tr => exact Or.inr ((out.key inv u t).2.1 tr hc hd)
    | none =>
      rw [zero t hc, Nat.add_zero]
      rcases gone t hc with z | g
      · exact Or.inl z
      · exact Or.inr ((out.key inv u t).2.2 g)

/-- The sequence numbers of a list of reads, as `Tls.ReadRunOk` states them. -/
def SeqsOk (rs : List Tls.ReadRec) : Prop :=
  ∀ i x, rs[i]? = some x → x.ctx.readSeq = acceptedCount (rs.take i) x.ctx.readKey

theorem SeqsOk.append {rs : List Tls.ReadRec} {x : Tls.ReadRec} (ok : SeqsOk rs)
    (last : x.ctx.readSeq = acceptedCount rs x.ctx.readKey) : SeqsOk (rs ++ [x]) := by
  intro i y hy
  rcases Nat.lt_trichotomy i rs.length with lt | rfl | gt
  · rw [List.getElem?_append_left lt] at hy
    rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
    exact ok i y hy
  · simp at hy
    subst hy
    simp [last]
  · have : (rs ++ [x])[i]? = none := by
      apply List.getElem?_eq_none
      simp; omega
    rw [this] at hy
    cases hy

/-! ## Over a run -/

section Run

variable (r : LabeledRun w k cfg)

theorem LabeledRun.earlyKept (r : LabeledRun w k cfg) : ∀ n, EarlyReadKept w cfg (r.states n)
  | 0 => by rw [r.initial]; exact EarlyReadKept.start w cfg _
  | n + 1 => (r.earlyKept n).step (r.step n)

/-- The records of the first `n` steps' frames. -/
def LabeledRun.reads (n : Nat) : List Tls.ReadRec := (r.frames n).map (·.record)

/-- RFC 8446 section 5.3, per key generation, over every held read slot:
the key of each name the state holds has the sequence number of the count
of frames deprotected under that name; a name it does not hold has no such
frame or is gone; no frame is deprotected under the plaintext name; and
each frame was read at the sequence number `Tls.ReadRunOk` asks. -/
structure LabeledRun.SeqInv (n : Nat) : Prop where
  plain : PlainZero (r.states n)
  held : ∀ t tr, nameKey (r.states n) (r.peerUpdates n) t = some tr →
    tr.sequence = acceptedCount (r.reads n) t
  gone : ∀ t, nameKey (r.states n) (r.peerUpdates n) t = none →
    acceptedCount (r.reads n) t = 0 ∨ NameGone (r.states n) (r.peerUpdates n) t
  zero : acceptedCount (r.reads n) .plaintext = 0
  seqs : SeqsOk (r.reads n)

theorem LabeledRun.reads_succ_frame {n : Nat} {wire : Bytes} {x : Bool × Tls.RecordOutcome}
    (h : r.Reading n) (input : r.inputs n = .record wire) (read : r.frameRead n = some x) :
    r.reads (n + 1) = r.reads n ++ [⟨r.readCtx n wire, wire, x.1⟩] := by
  unfold LabeledRun.reads
  rw [(r.frames_succ n).1 h.open_ wire x input read]
  simp [LabeledRun.frameOf]

theorem LabeledRun.reads_succ_other {n : Nat} (notRecord : ∀ wire, r.inputs n ≠ .record wire) :
    r.reads (n + 1) = r.reads n := by
  unfold LabeledRun.reads
  rw [(r.frames_succ n).2 (Or.inr (Or.inl notRecord))]

theorem LabeledRun.seqInv_zero : r.SeqInv 0 := by
  have none_ : ∀ u t, nameKey (r.states 0) u t = none := fun u t => by
    rw [r.initial]; cases t <;> simp [nameKey, IsApp]
  refine ⟨fun _ => by rw [r.initial], fun t tr h => ?_, fun _ _ => Or.inl rfl, rfl, ?_⟩
  · rw [none_] at h; cases h
  · intro i x hx
    simp [LabeledRun.reads, LabeledRun.frames, LabeledRun.frameAcc] at hx

/-- One step of `SeqInv`, from a move of the read slots by `adv`. -/
theorem LabeledRun.SeqInv.step {r : LabeledRun w k cfg} {n : Nat} (ih : r.SeqInv n)
    {adv : Tls.TrafficKey → Nat}
    (plain : PlainZero (r.states (n + 1)))
    (move : ∀ t tr', nameKey (r.states (n + 1)) (r.peerUpdates (n + 1)) t = some tr' →
      tr'.sequence = ((nameKey (r.states n) (r.peerUpdates n) t).map Traffic.sequence).getD 0 +
        adv t)
    (advHeld : ∀ t, 0 < adv t → (nameKey (r.states n) (r.peerUpdates n) t).isSome)
    (cntEq : ∀ t, acceptedCount (r.reads (n + 1)) t = acceptedCount (r.reads n) t + adv t)
    (zero : adv .plaintext = 0)
    (seqs : SeqsOk (r.reads (n + 1))) : r.SeqInv (n + 1) := by
  have pu := r.peerUpdates_succ n
  have key := count_step (r.readInv n) ((r.labeled n).readOut)
    (by rw [← pu]; exact move) advHeld cntEq ih.held ih.gone
  rw [← pu] at key
  exact ⟨plain, key.1, key.2, by rw [cntEq, ih.zero, zero], seqs⟩

/-- Section 5.3: the sequence number a frame's record was read at is the
number of earlier frames deprotected under the same key. -/
theorem LabeledRun.readCtx_seq {n : Nat} (ih : r.SeqInv n) (wire : Bytes) :
    (r.readCtx n wire).readSeq = acceptedCount (r.reads n) (r.readCtx n wire).readKey := by
  have shape := (r.readInv n).1
  simp only [LabeledRun.readCtx]
  by_cases plain : (readTraffic cfg (r.states n)).epoch = .plaintext
  · have e := readTraffic_plain shape plain
    have plainName : trafficName (readTraffic cfg (r.states n)) (r.peerUpdates n) = .plaintext := by
      simp [trafficName, plain]
    rw [plainName, ih.zero, e]
    exact ih.plain (by rw [← e]; exact plain)
  · exact ih.held _ _ (readTraffic_held shape plain _)

theorem LabeledRun.seqInv (r : LabeledRun w k cfg) : ∀ n, r.Reading n → r.SeqInv n
  | 0 => fun _ => r.seqInv_zero
  | n + 1 => fun h => by
    have before := h.mono (Nat.le_succ n)
    have ih := r.seqInv n before
    obtain ⟨up, reads⟩ := h n (by omega)
    have inv := r.readInv n
    by_cases isRecord : ∃ wire, r.inputs n = .record wire
    · obtain ⟨wire, input⟩ := isRecord
      obtain ⟨failed, closed⟩ := reads wire input
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
        ((r.frameRead_isSome_iff input).mpr ⟨failed, closed, up⟩)
      have rs := r.reads_succ_frame before input hx
      have seqs : SeqsOk (r.reads (n + 1)) := by
        rw [rs]; exact ih.seqs.append (r.readCtx_seq ih wire)
      obtain ⟨wire', record, input', _, _, _, _, _, outcome⟩ := r.frameRead_spec hx
      rw [input] at input'
      cases input'
      have cntOf : ∀ t, acceptedCount (r.reads (n + 1)) t = acceptedCount (r.reads n) t +
          if x.1 = true ∧ (r.readCtx n wire).readKey = t then 1 else 0 := fun t => by
        rw [rs, acceptedCount_append]
      have pu := r.peerUpdates_succ n
      -- Steps that deprotect nothing move the slots as `SeqOut` says.
      have plainStep : x.1 = false → SeqOut (r.states n) (r.states (n + 1)) (peerKU cfg (r.labels n)) →
          r.SeqInv (n + 1) := fun nd so => by
        refine ih.step (adv := fun _ => 0) (so.1 ih.plain) (fun t tr' hd => ?_) (fun _ h => by omega)
          (fun t => by rw [cntOf]; simp [nd]) rfl seqs
        rw [pu] at hd
        rw [so.2 _ t tr' hd]; rfl
      rcases outcome with ⟨_, _, e, _, o, d, _⟩ | ⟨_, _, _, deliver, d, _⟩ |
        ⟨info, clear, kind, content, _, _, _, prot, _, _, _, _, deliver, d, _⟩ |
        ⟨_, _, _, _, e, _, o, d, _⟩
      · exact plainStep d (SeqOut.slots (c := r.states n) (d := r.states (n + 1)) (by rw [e]) (by rw [e]) (by rw [o]; rfl))
      · exact plainStep d (deliver.seqOut failed inv)
      · -- A deprotected record: the key it was read with advances by one.
        let nm := trafficName (readTraffic cfg (r.states n)) (r.peerUpdates n)
        have like : ReadLike (r.states n) (bumpRead cfg { r.states n with earlySkipEnded := true }) :=
          ReadLike.trans (c := bumpRead cfg { r.states n with earlySkipEnded := true })
            (show ReadLike (r.states n) { r.states n with earlySkipEnded := true } from
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (ReadLike.bumpRead _)
        have invB := ReadOut.inv (Or.inr (like.move (cfg := cfg) False)) inv
        have so := deliver.seqOut (by rw [like.1]; exact failed) invB
        have early : cfg.side = .server → (r.states n).earlyAccepted = true →
            (r.states n).earlyEnded = false → (r.states n).earlyRead.isSome :=
          fun s a e => ((r.earlyKept n s).2.2.2.2.2 a e).1
        have bumped := bumpRead_nameKey inv.1 early prot (r.peerUpdates n)
        refine ih.step (adv := fun t => if t = nm then 1 else 0) ?_ (fun t tr' hd => ?_)
          (fun t pos => ?_) (fun t => ?_) ?_ seqs
        · refine so.1 fun pz => ?_
          have rb : (bumpRead cfg { r.states n with earlySkipEnded := true }).read =
              bump (r.states n).read ∨
              (bumpRead cfg { r.states n with earlySkipEnded := true }).read = (r.states n).read := by
            unfold bumpRead; split
            · exact Or.inr rfl
            · exact Or.inl rfl
          rcases rb with rb | rb <;> rw [rb] at pz ⊢
          · rw [bump_epoch] at pz
            have := ih.plain pz
            simp [bump, pz, this]
          · exact ih.plain pz
        · rw [pu] at hd
          rw [so.2 _ t tr' hd, bumped t]
        · have tn : t = nm := by by_contra ne; simp [ne] at pos
          rw [tn, readTraffic_held inv.1 prot]
          rfl
        · rw [cntOf, d]
          simp only [true_and, LabeledRun.readCtx]
          by_cases tn : t = nm
          · simp [tn, nm]
          · have : ¬ trafficName (readTraffic cfg (r.states n)) (r.peerUpdates n) = t :=
              fun h => tn h.symm
            simp [tn, this]
        · have : nm ≠ .plaintext := by
            simp only [nm, trafficName]
            cases he : (readTraffic cfg (r.states n)).epoch <;> simp_all
          simp [Ne.symm this]
      · exact plainStep d (SeqOut.slots (c := r.states n) (d := r.states (n + 1)) (by rw [e]) (by rw [e]) (by rw [o]; rfl))
    · have notRecord : ∀ wire, r.inputs n ≠ .record wire := fun wire h => isRecord ⟨wire, h⟩
      have so := (r.labeled n).seqOut notRecord inv
      have rs := r.reads_succ_other notRecord
      have pu := r.peerUpdates_succ n
      refine ih.step (adv := fun _ => 0) (so.1 ih.plain) (fun t tr' hd => ?_) (fun _ h => by omega)
        (fun t => by rw [rs]; rfl) rfl (by rw [rs]; exact ih.seqs)
      rw [pu] at hd
      rw [so.2 _ t tr' hd]; rfl

/-- RFC 8446 section 5.3: every read key the state before step `n` holds
has the sequence number of the count of frames deprotected under its name
(review 2107's `read_slot_count`). -/
theorem LabeledRun.read_slot_count {n : Nat} (h : r.Reading n) {t : Tls.TrafficKey} {tr : Traffic}
    (slot : r.readAt n t = some tr) : tr.sequence = acceptedCount (r.reads n) t := by
  rw [r.readAt_eq] at slot
  exact (r.seqInv n h).held t tr slot

/-- Every frame of the first `n` steps is the read of a record step before
`n`. -/
theorem LabeledRun.reads_step (r : LabeledRun w k cfg) :
    ∀ n, r.Reading n → ∀ (i : Nat) (x : Tls.ReadRec), (r.reads n)[i]? = some x →
      ∃ m wire y, m < n ∧ r.inputs m = .record wire ∧ r.frameRead m = some y ∧
        x = (⟨r.readCtx m wire, wire, y.1⟩ : Tls.ReadRec)
  | 0 => fun _ i x hx => by
    simp [LabeledRun.reads, LabeledRun.frames, LabeledRun.frameAcc] at hx
  | n + 1 => fun h i x hx => by
    have before := h.mono (Nat.le_succ n)
    have ih := r.reads_step n before
    by_cases isRecord : ∃ wire, r.inputs n = .record wire
    · obtain ⟨wire, input⟩ := isRecord
      obtain ⟨up, reads⟩ := h n (by omega)
      obtain ⟨failed, closed⟩ := reads wire input
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
        ((r.frameRead_isSome_iff input).mpr ⟨failed, closed, up⟩)
      rw [r.reads_succ_frame before input hy] at hx
      rcases Nat.lt_or_ge i (r.reads n).length with lt | ge
      · rw [List.getElem?_append_left lt] at hx
        obtain ⟨m, w', y', lt', rest⟩ := ih i x hx
        exact ⟨m, w', y', by omega, rest⟩
      · rw [List.getElem?_append_right ge] at hx
        cases e : i - (r.reads n).length with
        | zero => rw [e] at hx; simp at hx; exact ⟨n, wire, y, by omega, input, hy, hx.symm⟩
        | succ j => rw [e] at hx; simp at hx
    · have notRecord : ∀ wire, r.inputs n ≠ .record wire := fun wire h => isRecord ⟨wire, h⟩
      rw [r.reads_succ_other notRecord] at hx
      obtain ⟨m, w', y', lt', rest⟩ := ih i x hx
      exact ⟨m, w', y', by omega, rest⟩

end Run

/-! ## Deprotection, against the protocol's `deprotectWith` -/

/-- A record the engine decoded parses as exactly one `TLSCiphertext`, with
the same fields (RFC 8446 section 5.2). -/
theorem ciphertext_of_plaintext {wire : Bytes} {record : Tls.TLSPlaintext} {rc : Tls.TLSCiphertext}
    (hp : Tls.tlsPlaintextG.Parses wire record) (hc : Tls.tlsCiphertextG.Parses wire rc) :
    rc = ⟨record.ctype, record.legacyRecordVersion, record.fragment⟩ := by
  have e := hc.2.trans hp.2.symm
  simp only [Tls.tlsCiphertextG, Tls.tlsPlaintextG, List.append_assoc] at e
  obtain ⟨h1, e⟩ := Tls.u8_prefix e
  obtain ⟨h2, e⟩ := Tls.u16_prefix e
  obtain ⟨_, h3⟩ := List.append_inj e (by simp [Tls.length_be])
  cases rc
  simp_all

/-- The suite the engine opens with is the read key's own suite: the PSK's
for the early key, which accepting early data made the connection's suite
(`EarlyReadKept`, RFC 8446 section 4.2.10). -/
theorem readTraffic_suite {c : State} (kept : EarlyReadKept w cfg c) (shape : ReadShape cfg c) :
    trafficSuite c (readTraffic cfg c) = c.suite := by
  by_cases cond : cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false
  · have same := ((kept cond.1).2.2.2.2.2 cond.2.1 cond.2.2).2.2
    unfold trafficSuite; split <;> simp [same]
  · rw [readTraffic_main cond]
    exact trafficSuite_of shape.2.1

section Run

variable (r : LabeledRun w k cfg)

/-- RFC 8446 sections 5.2 and 5.3: a frame's record was deprotected exactly
when its context is protected and the protocol's `deprotectWith`, under the
run's read crypto, opens it. -/
theorem LabeledRun.frame_deprotected {m N : Nat} {wire : Bytes} {x : Bool × Tls.RecordOutcome}
    (le : m ≤ N) (input : r.inputs m = .record wire) (hx : r.frameRead m = some x) :
    x.1 = true ↔ (r.readCtx m wire).readProtected = true ∧
      ∃ rc pt, Tls.tlsCiphertextG.Parses wire rc ∧ rc.opaqueType = Tls.ContentType.applicationData ∧
        Tls.deprotectWith (r.readCrypto N) (r.readCtx m wire) rc = some pt := by
  obtain ⟨wire', record, input', _, _, _, dec, _, outcome⟩ := r.frameRead_spec hx
  rw [input] at input'
  cases input'
  have hp := (decodeRecord_sound dec).1
  have hc0 : Tls.tlsCiphertextG.Parses wire ⟨record.ctype, record.legacyRecordVersion, record.fragment⟩ :=
    ⟨hp.1, hp.2⟩
  have services := r.supported.recordServices
  have ad : Tls.additionalData ⟨record.ctype, record.legacyRecordVersion, record.fragment⟩ =
      w.header record.ctype record.legacyRecordVersion record.fragment.length := by
    rw [services.header]; rfl
  have shape := (r.readInv m).1
  let c := r.states m
  let u := r.peerUpdates m
  -- The run's decryption under the name of the key the engine reads with.
  have opens : (readTraffic cfg c).epoch ≠ .plaintext → ∀ (nonce additional ciphertext : Bytes),
      (r.readCrypto N).decrypt (trafficName (readTraffic cfg c) u) nonce additional ciphertext =
        (k.suite c.suite).bind fun info =>
          k.aeadOpen c.suite (keyBytes w k c (readTraffic cfg c) info) nonce additional ciphertext := by
    intro prot nonce additional ciphertext
    have at_ : r.readAt m (trafficName (readTraffic cfg c) u) = some (readTraffic cfg c) := by
      rw [r.readAt_eq]; exact readTraffic_held shape prot u
    rw [(r.readCrypto_at le at_).1, readTraffic_suite (r.earlyKept m) shape]
  have ivOf : (readTraffic cfg c).epoch ≠ .plaintext → ∀ info, k.suite c.suite = some info →
      (r.readCrypto N).iv (trafficName (readTraffic cfg c) u) =
        trafficIv w k c (readTraffic cfg c) info := by
    intro prot info suite
    have at_ : r.readAt m (trafficName (readTraffic cfg c) u) = some (readTraffic cfg c) := by
      rw [r.readAt_eq]; exact readTraffic_held shape prot u
    exact (r.readCrypto_at le at_).2 info (by rw [readTraffic_suite (r.earlyKept m) shape]; exact suite)
  have protName : (readTraffic cfg c).epoch ≠ .plaintext →
      (r.readCtx m wire).readProtected = true := by
    intro prot
    simp only [LabeledRun.readCtx, Tls.RecordCtx.readProtected, trafficName]
    cases he : (readTraffic cfg c).epoch <;> simp_all [c]
  have plainName : (readTraffic cfg c).epoch = .plaintext →
      (r.readCtx m wire).readProtected = false := by
    intro plain
    simp [LabeledRun.readCtx, Tls.RecordCtx.readProtected, trafficName, c, plain]
  constructor
  · intro dep
    rcases outcome with ⟨_, _, _, _, _, d, _⟩ | ⟨_, _, _, _, d, _⟩ |
      ⟨info, clear, kind, content, _, outer, suite, prot, _, opened, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, d, _⟩
    · rw [d] at dep; cases dep
    · rw [d] at dep; cases dep
    · refine ⟨protName prot, _, clear, hc0, outer, ?_⟩
      simp only [Tls.deprotectWith]
      rw [show (r.readCtx m wire).readKey = trafficName (readTraffic cfg c) u from rfl,
        show (r.readCtx m wire).readSeq = (readTraffic cfg c).sequence from rfl]
      rw [opens prot, ivOf prot info suite, suite, ad]
      simp only [Option.bind_some]
      rw [← opened, nonce_eq]
    · rw [d] at dep; cases dep
  · rintro ⟨protected_, rc, pt, hc, outer, opened⟩
    have e := ciphertext_of_plaintext hp hc
    subst e
    rcases outcome with ⟨ccs, _, _, _, _, _, _⟩ | ⟨_, _, plain, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, d, _⟩ |
      ⟨skippable, _, fails, _, _, _, _, _, _⟩
    · simp only at outer; rw [ccs] at outer; cases outer
    · rw [plainName plain] at protected_; cases protected_
    · exact d
    · exfalso
      obtain ⟨_, _, notAccepted, _, _, _, window⟩ := skippable
      have rt : readTraffic cfg c = c.read := readTraffic_main (by simp [c, notAccepted])
      by_cases prot : (readTraffic cfg c).epoch = .plaintext
      · rw [plainName prot] at protected_; cases protected_
      rcases fails with none_ | ⟨_, allFail⟩
      · rcases window with retry | some_
        · have early : EarlyPhase c.phase := Or.inr (Or.inr retry)
          exact prot (by rw [rt]; by_contra p; exact shape.2.2.2.2.2.2 p early)
        · rw [none_] at some_; cases some_
      · simp only [Tls.deprotectWith] at opened
        rw [show (r.readCtx m wire).readKey = trafficName (readTraffic cfg c) u from rfl,
          show (r.readCtx m wire).readSeq = (readTraffic cfg c).sequence from rfl] at opened
        rw [opens prot] at opened
        cases suite : k.suite c.suite with
        | none => rw [suite] at opened; cases opened
        | some info =>
          rw [suite, ivOf prot info suite, ad] at opened
          simp only [Option.bind_some] at opened
          rw [← nonce_eq, rt] at opened
          rw [allFail info suite] at opened
          cases opened

/-- `Tls.ReadRunOk` on the frames of the first `n` steps, under the run's
read crypto at any later step, for every key labeling that names each
frame's own read key. The sequence numbers and the deprotection outcome are
proved here; the key names are `Tls.runReadKey`'s by R7
(`ReceiveContextBound`). -/
theorem LabeledRun.reads_readRunOk {n N : Nat} (h : r.Reading n) (le : n ≤ N)
    {key : Nat → Tls.TrafficKey}
    (keys : ∀ i x, (r.reads n)[i]? = some x → x.ctx.readKey = key i) :
    Tls.ReadRunOk (r.readCrypto N) key (r.reads n) := by
  intro i x hx
  refine ⟨keys i x hx, (r.seqInv n h).seqs i x hx, ?_⟩
  obtain ⟨m, wire, y, lt, input, hy, rfl⟩ := r.reads_step n h i x hx
  exact r.frame_deprotected (by omega) input hy

end Run

#print axioms LabeledRun.seqInv
#print axioms LabeledRun.read_slot_count
#print axioms LabeledRun.frame_deprotected
#print axioms LabeledRun.reads_readRunOk


end

end TlsEngine
