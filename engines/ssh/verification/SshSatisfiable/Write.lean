import SshSatisfiable.Read

/-! The example's writer: the bytes for the engine's transport outputs.

Each packet is framed with the least padding RFC 4253 section 6 allows
(zero bytes; the obligations constrain only the padding's length), MACed
with its stamp's keys and encrypted in its key epoch's stream. Lines before
the identification end in CR LF. The writer works output by output, so more
outputs only append bytes. -/

namespace SshSpec.Satisfiable

open Ssh

/-! ## One packet -/

/-- RFC 4253 section 6: the alignment of an epoch's packets. -/
def alignOf (s : EpochState) : Nat := max s.cipher.framingBlock 8

theorem alignOf_cases (s : EpochState) : alignOf s = 8 ∨ alignOf s = 16 := by
  unfold alignOf
  cases s.cipher with
  | cbc b _ => cases b <;> simp [CipherAlg.framingBlock, BlockAlg.blockLen]
  | _ => simp [CipherAlg.framingBlock]

/-- The least padding length: at least four bytes, aligned. -/
def padLen (a c : Nat) : Nat := 4 + (a - (9 + c) % a) % a

theorem padLen_facts {a : Nat} (h : a = 8 ∨ a = 16) (c : Nat) :
    4 ≤ padLen a c ∧ padLen a c ≤ 255 ∧ (5 + c + padLen a c) % a = 0 ∧ 16 ≤ 5 + c + padLen a c ∧
      a ≤ 5 + c + padLen a c := by
  rcases h with rfl | rfl <;> (unfold padLen; omega)

theorem padLen_le {a : Nat} (h : a = 8 ∨ a = 16) {c pad : Nat} (h4 : 4 ≤ pad)
    (hal : (5 + c + pad) % a = 0) : padLen a c ≤ pad := by
  rcases h with rfl | rfl <;> (unfold padLen; omega)

/-- RFC 4253 section 6.2: the compressed payload under the example's zlib. -/
def compOf (s : EpochState) (payload : Bytes) : Bytes :=
  match s.comp with
  | .none => payload
  | .zlib => 0 :: payload

theorem compOf_ok (s : EpochState) (pi po : List Bytes) (payload : Bytes) :
    CompressOk toyPrims s.comp pi po payload (compOf s payload) := by
  unfold compOf
  cases s.comp <;> rfl

theorem compOf_eq {s : EpochState} {pi po : List Bytes} {payload c : Bytes}
    (h : CompressOk toyPrims s.comp pi po payload c) : c = compOf s payload := by
  unfold compOf
  cases hz : s.comp <;> rw [hz] at h
  · exact h
  · exact h

/-- The unencrypted packet of a payload in an epoch. -/
def unencOf (s : EpochState) (payload : Bytes) : Bytes :=
  unencryptedPacket (compOf s payload)
    (List.replicate (padLen (alignOf s) (compOf s payload).length) 0)

theorem length_unencOf (s : EpochState) (payload : Bytes) :
    (unencOf s payload).length = 5 + (compOf s payload).length +
      padLen (alignOf s) (compOf s payload).length := by
  simp [unencOf, length_unencryptedPacket]

theorem unencOf_aligned (s : EpochState) (payload : Bytes) :
    cipherBlk s.cipher ∣ (unencOf s payload).length := by
  apply Nat.dvd_trans (cipherBlk_dvd_align s.cipher)
  rw [length_unencOf]
  exact Nat.dvd_of_mod_eq_zero (padLen_facts (alignOf_cases s) _).2.2.1

theorem mac_length (s : EpochState) (seq : Nat) (u : Bytes) :
    ((s.framing toyPrims).mac seq u).length = (s.framing toyPrims).macLen := by
  simp only [EpochState.framing]
  cases s.mac <;> simp [MacAlg.compute, hmac, toyPrims, MacAlg.len]

theorem sendPacket_unencOf (s : EpochState) (limit seq : Nat) (payload : Bytes)
    (hfit : (unencOf s payload).length + s.mac.len ≤ limit)
    (hsmall : (unencOf s payload).length < 2 ^ 32 + 4) :
    SendPacket (s.framing toyPrims) limit seq (compOf s payload) (unencOf s payload)
      ((s.framing toyPrims).mac seq (unencOf s payload)) := by
  have hf := padLen_facts (alignOf_cases s) (compOf s payload).length
  have hl := length_unencOf s payload
  refine ⟨List.replicate (padLen (alignOf s) (compOf s payload).length) 0, ?_, ?_, ?_, ?_, ?_, rfl,
    rfl, mac_length s seq _, ?_⟩
  · simp; exact hf.1
  · simp; exact hf.2.1
  · simp only [List.length_replicate]; exact hf.2.2.1
  · simp only [List.length_replicate]
    have : (s.framing toyPrims).blockSize ≤ alignOf s := le_max_left _ _
    exact max_le hf.2.2.2.1 (le_trans this hf.2.2.2.2)
  · simp only [List.length_replicate]; omega
  · rw [mac_length]; exact hfit

/-- The example's packet is no longer than any packet a sender may emit for
the same payload in the same epoch. -/
theorem unencOf_le {s : EpochState} {limit seq : Nat} {payload c u m : Bytes}
    {pi po : List Bytes} (hz : CompressOk toyPrims s.comp pi po payload c)
    (h : SendPacket (s.framing toyPrims) limit seq c u m) :
    (unencOf s payload).length ≤ u.length ∧ u.length + m.length ≤ limit ∧ m.length = s.mac.len ∧
      u.length < 2 ^ 32 + 4 := by
  obtain ⟨pad, h4, _, hal, _, hfit, hu, _, hml, hmax⟩ := h
  have hc := compOf_eq hz
  subst hc
  have hle := padLen_le (alignOf_cases s) h4 hal
  have hu' : u.length = 5 + (compOf s payload).length + pad.length := by
    rw [hu, length_unencryptedPacket]
  refine ⟨by rw [length_unencOf, hu']; omega, hmax, hml, by omega⟩

/-! ## Bounds for the example's packets -/

theorem padLen_le19 {a : Nat} (h : a = 8 ∨ a = 16) (c : Nat) : padLen a c ≤ 19 := by
  rcases h with rfl | rfl <;> (unfold padLen; omega)

theorem unencOf_small (s : EpochState) (payload : Bytes) :
    (unencOf s payload).length ≤ payload.length + 25 := by
  rw [length_unencOf]
  have := padLen_le19 (alignOf_cases s) (compOf s payload).length
  have : (compOf s payload).length ≤ payload.length + 1 := by
    unfold compOf; cases s.comp <;> simp
  omega

theorem macLen_small (s : EpochState) : s.mac.len ≤ 20 := by
  cases s.mac <;> decide

/-! ## One direction -/

/-- The example's unencrypted packets, MACs and compressed payloads for the
payloads `pay` under the epochs `ES`. -/
def encU (ES : Nat → Option EpochState) (pay : List Bytes) (i : Nat) : Bytes :=
  match ES (epochIdxExcept [] pay i) with
  | some s => unencOf s (pay.getD i [])
  | none => []

def encM (ES : Nat → Option EpochState) (pay : List Bytes) (i : Nat) : Bytes :=
  match ES (epochIdxExcept [] pay i) with
  | some s => (s.framing toyPrims).mac (seqNo i) (encU ES pay i)
  | none => []

/-- The example's MAC of packet `i` under the sequence numbers `seq`. -/
def encMSeq (seq : Nat → Nat) (ES : Nat → Option EpochState) (pay : List Bytes) (i : Nat) :
    Bytes :=
  match ES (epochIdxExcept [] pay i) with
  | some s => (s.framing toyPrims).mac (seq i) (encU ES pay i)
  | none => []

def encC (ES : Nat → Option EpochState) (pay : List Bytes) (i : Nat) : Bytes :=
  match ES (epochIdxExcept [] pay i) with
  | some s => compOf s (pay.getD i [])
  | none => []

def rangeMap (n : Nat) (f : Nat → Bytes) : List Bytes := (List.range n).map f

theorem getD_rangeMap {n : Nat} {f : Nat → Bytes} {i : Nat} (h : i < n) :
    (rangeMap n f).getD i [] = f i := by
  simp [rangeMap, List.getD_eq_getElem?_getD, h]

theorem length_rangeMap (n : Nat) (f : Nat → Bytes) : (rangeMap n f).length = n := by
  simp [rangeMap]

/-- The example's bytes for a direction. -/
def encode (ES : Nat → Option EpochState) (pay : List Bytes) : Bytes :=
  formula ES [] pay (rangeMap pay.length (encU ES pay)) (rangeMap pay.length (encM ES pay))

/-- The example's bytes for a direction under the sequence numbers `seq`:
`encode` is the case without strict KEX, `seq = seqNo`. -/
def encodeSeq (seq : Nat → Nat) (ES : Nat → Option EpochState) (pay : List Bytes) : Bytes :=
  formula ES [] pay (rangeMap pay.length (encU ES pay)) (rangeMap pay.length (encMSeq seq ES pay))

/-- The example's bytes, MACed with the connection's sequence numbers
(`seqAt`), are a sending direction whenever each payload is one a sender may
send in its epoch. -/
theorem encodeSeq_ok (strict : Strict) (dir : Dir) (K : List KexOutput) (peer : Limits)
    (pay : List Bytes)
    (h : ∀ i < pay.length, ∃ s, epochAt toyPrims dir K (epochIdxExcept [] pay i) = some s ∧
      pay.getD i [] ≠ [] ∧ (pay.getD i []).length ≤ peer.payload ∧
      (unencOf s (pay.getD i [])).length + s.mac.len ≤ peer.total ∧
      (unencOf s (pay.getD i [])).length < 2 ^ 32 + 4) :
    SendDirectionOk toyPrims dir K peer pay
      (encodeSeq (seqAt strict [] pay) (epochAt toyPrims dir K) pay) strict := by
  refine ⟨rangeMap pay.length (encC (epochAt toyPrims dir K) pay),
    rangeMap pay.length (encU (epochAt toyPrims dir K) pay),
    rangeMap pay.length (encMSeq (seqAt strict [] pay) (epochAt toyPrims dir K) pay),
    length_rangeMap _ _, length_rangeMap _ _, length_rangeMap _ _, fun i hi => ?_, rfl⟩
  obtain ⟨s, hs, hne, hpl, hfit, hsmall⟩ := h i hi
  refine ⟨s, hs, ?_, Or.inr hne, hpl, ?_⟩
  · rw [getD_rangeMap hi]
    simp only [encC, hs]
    exact compOf_ok s _ _ _
  · rw [getD_rangeMap hi, getD_rangeMap hi, getD_rangeMap hi]
    simp only [encC, encU, encMSeq, hs]
    exact sendPacket_unencOf s _ _ _ hfit hsmall

/-- The example's bytes are a sending direction whenever each payload is
one a sender may send in its epoch. -/
theorem encode_ok (dir : Dir) (K : List KexOutput) (peer : Limits) (pay : List Bytes)
    (h : ∀ i < pay.length, ∃ s, epochAt toyPrims dir K (epochIdxExcept [] pay i) = some s ∧
      pay.getD i [] ≠ [] ∧ (pay.getD i []).length ≤ peer.payload ∧
      (unencOf s (pay.getD i [])).length + s.mac.len ≤ peer.total ∧
      (unencOf s (pay.getD i [])).length < 2 ^ 32 + 4) :
    SendDirectionOk toyPrims dir K peer pay (encode (epochAt toyPrims dir K) pay) :=
  encodeSeq_ok .off dir K peer pay h

theorem encodeSeq_pieces (seq : Nat → Nat) (ES : Nat → Option EpochState)
    (hES : ∀ e s, ES e = some s → s.iv.length = s.cipher.ivLen) (pay : List Bytes)
    (h : ∀ i < pay.length, ∃ s, ES (epochIdxExcept [] pay i) = some s) :
    encodeSeq seq ES pay = ((List.range pay.length).map
      (piece ES [] pay (rangeMap pay.length (encU ES pay))
        (rangeMap pay.length (encMSeq seq ES pay)))).flatten := by
  apply formula_eq_pieces ES hES [] pay _ _ (length_rangeMap _ _) (length_rangeMap _ _)
  intro i hi
  obtain ⟨s, hs⟩ := h i hi
  refine ⟨s, hs, ?_⟩
  rw [getD_rangeMap hi]
  simp only [encU, hs]
  exact unencOf_aligned s _

/-! ## Epoch numbers -/

theorem epochIdxExcept_nil_eq (pay : List Bytes) : ∀ i, epochIdxExcept [] pay i = epochIdx pay i
  | 0 => by simp [epochIdxExcept, epochIdx]
  | i + 1 => by
    by_cases hi : i < pay.length
    · have ih := epochIdxExcept_nil_eq pay i
      unfold epochIdxExcept epochIdx at *
      rw [Nat.min_eq_left (by omega), List.range_succ, List.filter_append,
        List.length_append, List.take_add_one, List.getElem?_eq_getElem hi,
        List.filter_append, List.length_append]
      rw [Nat.min_eq_left (by omega)] at ih
      rw [ih]
      simp only [List.filter_cons, List.filter_nil, List.getElem?_eq_getElem hi,
        List.contains_nil, Bool.not_false, Bool.true_and, Option.toList_some]
      congr 1
      split <;> split <;> simp_all
    · rw [epochIdxExcept_ge [] pay (by omega), ← epochIdxExcept_ge [] pay (show pay.length ≤ i by omega),
        epochIdxExcept_nil_eq pay i]
      unfold epochIdx
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-! ## The transport outputs -/

/-- RFC 4253 section 4.2: the identification as the example sends it. A
1.99 compatibility identification whose CR LF line would pass 255 bytes is
ended with LF alone (section 5.1); every other one with CR LF. -/
def greet (v : Ident) : Bytes :=
  if v.proto = nm "1.99" ∧ 255 < (identLine v).length then identBody v ++ [10] else identLine v

/-- The lines before the identification, and the rest. -/
def prePart : List TransportOutput → List Bytes × List TransportOutput
  | .preamble l :: r => ((prePart r).1.cons l, (prePart r).2)
  | r => ([], r)

/-- The packets at the front. -/
def pktPart : List TransportOutput → List Packet
  | .packet p :: r => p :: pktPart r
  | _ => []

/-- The message bytes of the packets. -/
def msgsOf (pkts : List Packet) : List Bytes := pkts.map (fun p => encodeMsg p.message)

/-- A packet's own epoch state, from its stamp. -/
def stampState (p : Packet) : Option EpochState := Interface.epochOf p.material .s2c

def unencW (pkts : List Packet) (i : Nat) : Bytes :=
  match pkts[i]? with
  | some p => match stampState p with
    | some s => unencOf s (encodeMsg p.message)
    | none => []
  | none => []

/-- Packet `i`'s bytes, from the packets up to it, MACed with the sequence
number the engine stamped on it. -/
def pieceW (pkts : List Packet) (i : Nat) : Bytes :=
  match pkts[i]? with
  | some p => match stampState p with
    | some s =>
      (((s.cipherOf toyPrims).encrypt
        (((priorIdx [] (msgsOf pkts) i).map (unencW pkts)).flatten ++ unencW pkts i)).drop
          ((priorIdx [] (msgsOf pkts) i).map (unencW pkts)).flatten.length) ++
        (s.framing toyPrims).mac p.sequence.toNat (unencW pkts i)
    | none => []
  | none => []

/-- The packets whose stamps name an epoch state, from the front. -/
def goodLen (pkts : List Packet) : Nat :=
  (pkts.takeWhile (fun p => (stampState p).isSome)).length

def packetBytes (pkts : List Packet) : Bytes :=
  ((List.range (goodLen pkts)).map (pieceW pkts)).flatten

/-- The example's writer. -/
def writeOuts (outs : List TransportOutput) : Bytes :=
  ((prePart outs).1.map (· ++ [13, 10])).flatten ++
    match (prePart outs).2 with
    | .identification v :: r => greet v ++ packetBytes (pktPart r)
    | _ => []

/-! ## More outputs only append bytes -/

theorem prePart_append_nil : ∀ (outs more : List TransportOutput), (prePart outs).2 = [] →
    prePart (outs ++ more) = ((prePart outs).1 ++ (prePart more).1, (prePart more).2)
  | [], more, _ => by simp [prePart]
  | .preamble l :: r, more, h => by
    simp only [prePart] at h
    simp only [List.cons_append, prePart, prePart_append_nil r more h, List.cons_append]
  | .identification _ :: _, _, h => by simp [prePart] at h
  | .packet _ :: _, _, h => by simp [prePart] at h
  | .close :: _, _, h => by simp [prePart] at h

theorem prePart_append_cons : ∀ (outs more : List TransportOutput) (o : TransportOutput)
    (r : List TransportOutput), (prePart outs).2 = o :: r →
    prePart (outs ++ more) = ((prePart outs).1, o :: (r ++ more))
  | [], _, _, _, h => by simp [prePart] at h
  | .preamble l :: t, more, o, r, h => by
    simp only [prePart] at h
    simp only [List.cons_append, prePart, prePart_append_cons t more o r h]
  | .identification v :: t, more, o, r, h => by
    simp only [prePart, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [prePart]
  | .packet p :: t, more, o, r, h => by
    simp only [prePart, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [prePart]
  | .close :: t, more, o, r, h => by
    simp only [prePart, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [prePart]

theorem pktPart_prefix : ∀ (r more : List TransportOutput), pktPart r <+: pktPart (r ++ more)
  | [], _ => List.nil_prefix
  | .packet p :: r, more => by
    simp only [List.cons_append, pktPart]
    exact List.cons_prefix_cons.mpr ⟨rfl, pktPart_prefix r more⟩
  | .preamble _ :: _, _ => by simp [pktPart]
  | .identification _ :: _, _ => by simp [pktPart]
  | .close :: _, _ => by simp [pktPart]

theorem goodLen_le (pkts : List Packet) : goodLen pkts ≤ pkts.length :=
  (List.takeWhile_sublist _).length_le

theorem goodLen_append (pkts more : List Packet) : goodLen pkts ≤ goodLen (pkts ++ more) := by
  unfold goodLen
  induction pkts with
  | nil => simp
  | cons p pkts ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    split <;> simp [ih]

theorem msgsOf_append (pkts more : List Packet) : msgsOf (pkts ++ more) = msgsOf pkts ++ msgsOf more := by
  simp [msgsOf]

theorem priorIdx_append (ig : List Nat) (pay q : List Bytes) {i : Nat} (h : i ≤ pay.length) :
    priorIdx ig (pay ++ q) i = priorIdx ig pay i := by
  rw [← priorIdx_take ig (pay ++ q) (le_refl i), ← priorIdx_take ig pay (le_refl i),
    List.take_append_of_le_length h]

theorem unencW_append (pkts more : List Packet) {i : Nat} (h : i < pkts.length) :
    unencW (pkts ++ more) i = unencW pkts i := by
  simp [unencW, List.getElem?_append_left h]

theorem pieceW_append (pkts more : List Packet) {i : Nat} (h : i < pkts.length) :
    pieceW (pkts ++ more) i = pieceW pkts i := by
  have hm : (msgsOf pkts).length = pkts.length := by simp [msgsOf]
  have hp : priorIdx [] (msgsOf (pkts ++ more)) i = priorIdx [] (msgsOf pkts) i := by
    rw [msgsOf_append, priorIdx_append [] _ _ (by omega)]
  have hu : ((priorIdx [] (msgsOf pkts) i).map (unencW (pkts ++ more))) =
      ((priorIdx [] (msgsOf pkts) i).map (unencW pkts)) := by
    apply List.map_congr_left
    intro j hj
    exact unencW_append pkts more (by have := (mem_priorIdx.mp hj).1; omega)
  simp only [pieceW, List.getElem?_append_left h, hp, hu, unencW_append pkts more h]

theorem packetBytes_prefix (pkts more : List Packet) :
    packetBytes pkts <+: packetBytes (pkts ++ more) := by
  unfold packetBytes
  have hg := goodLen_le pkts
  have : ((List.range (goodLen pkts)).map (pieceW pkts)) =
      ((List.range (goodLen pkts)).map (pieceW (pkts ++ more))) := by
    apply List.map_congr_left
    intro i hi
    exact (pieceW_append pkts more (by have := List.mem_range.mp hi; omega)).symm
  rw [this]
  exact flatten_range_prefix _ (goodLen_append pkts more)

theorem writePrefix (outs more : List TransportOutput) :
    writeOuts outs <+: writeOuts (outs ++ more) := by
  unfold writeOuts
  cases hr : (prePart outs).2 with
  | nil =>
    simp only [prePart_append_nil outs more hr, List.map_append, List.flatten_append,
      List.append_nil, List.append_assoc]
    exact List.prefix_append _ _
  | cons o r =>
    rw [prePart_append_cons outs more o r hr]
    apply List.prefix_append_right_inj _ |>.mpr
    cases o with
    | identification v =>
      simp only
      apply (List.prefix_append_right_inj _).mpr
      obtain ⟨t, ht⟩ := pktPart_prefix r more
      rw [← ht]
      exact packetBytes_prefix _ _
    | _ => simp

/-! ## Outputs that some bytes carry are written as such bytes -/

theorem prePart_lines : ∀ (pre : List Bytes) (rest : List TransportOutput),
    (∀ l, rest.head? ≠ some (.preamble l)) →
    prePart (pre.map .preamble ++ rest) = (pre, rest)
  | [], rest, h => by
    cases rest with
    | nil => rfl
    | cons o r =>
      cases o with
      | preamble l => exact absurd rfl (h l)
      | _ => rfl
  | l :: pre, rest, h => by
    simp only [List.map_cons, List.cons_append, prePart, prePart_lines pre rest h]

theorem pktPart_packets : ∀ (pkts : List Packet) (closed : Bool),
    pktPart (pkts.map .packet ++ (if closed then [.close] else [])) = pkts
  | [], closed => by cases closed <;> rfl
  | p :: pkts, closed => by simp only [List.map_cons, List.cons_append, pktPart, pktPart_packets pkts]

theorem greet_ok {pre : List Bytes} {v : Ident} {greeting : Bytes}
    (h : ServerGreetingSendValid (pre.map (fun l => (l, true))) v greeting) :
    ServerGreetingSendValid (pre.map (fun l => (l, true))) v
      ((pre.map (· ++ [13, 10])).flatten ++ greet v) := by
  have hflat : ((pre.map (fun l => (l, true))).map
      (fun (x : Bytes × Bool) => x.1 ++ (if x.2 then [13, 10] else [10]))).flatten =
      (pre.map (· ++ [13, 10])).flatten := by
    simp [List.map_map, Function.comp_def]
  rcases h with ⟨hv, hl, _⟩ | ⟨hp, hs, hc, hpre, hw, hlen⟩
  · left
    refine ⟨hv, hl, ?_⟩
    have : greet v = identLine v := by
      unfold greet
      split
      · rename_i h
        have h1 := h.1
        rw [hv.1] at h1
        exact absurd h1 (by decide)
      · rfl
    rw [this]
    simp only [hflat]
  · right
    have hpre' : pre = [] := by simpa using hpre
    subst hpre'
    refine ⟨hp, hs, hc, hpre, ?_, ?_⟩
    · unfold greet
      split
      · right; simp
      · left; simp
    · unfold greet
      split
      · rename_i hbig
        rcases hw with hw | hw
        · rw [hw] at hlen; exact absurd hlen (by omega)
        · simp only [List.map_nil, List.flatten_nil, List.nil_append]
          rw [← hw]; exact hlen
      · rename_i hsmall
        simp only [List.map_nil, List.flatten_nil, List.nil_append]
        rw [hp] at hsmall
        simp at hsmall
        omega

theorem stamps_good {P : Prims} {peer : Limits} {pkts : List Packet} {wire : Bytes}
    {K : List KexOutput} {strict : Strict}
    (hep : ∀ p ∈ pkts, Interface.epochOf p.material .s2c = epochAt P .s2c K p.epoch)
    (hdir : SendDirectionOk P .s2c K peer (msgsOf pkts) wire strict)
    (hstamp : ∀ i p, pkts[i]? = some p → p.epoch = epochIdx (msgsOf pkts) i) :
    ∀ i (hi : i < pkts.length), ∃ s, epochAt P .s2c K (epochIdxExcept [] (msgsOf pkts) i) = some s ∧
      stampState pkts[i] = some s := by
  intro i hi
  obtain ⟨_, _, _, _, _, _, h4, _⟩ := hdir
  obtain ⟨s, hs, _⟩ := h4 i (by simp [msgsOf]; exact hi)
  refine ⟨s, hs, ?_⟩
  have e1 := hep pkts[i] (List.getElem_mem hi)
  have e2 := hstamp i pkts[i] (List.getElem?_eq_getElem hi)
  unfold stampState
  rw [e1, e2, ← epochIdxExcept_nil_eq]
  exact hs

theorem goodLen_full {pkts : List Packet} (h : ∀ i (hi : i < pkts.length), (stampState pkts[i]).isSome) :
    goodLen pkts = pkts.length := by
  unfold goodLen
  have hall : ∀ p ∈ pkts, (stampState p).isSome = true := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact h i hi
  have := List.takeWhile_append_of_pos (l₂ := []) hall
  simp only [List.append_nil, List.takeWhile_nil] at this
  rw [this]

/-- Stamps tied to the protocol epochs and sequence numbers make the
writer's packet bytes equal to the protocol's epoch-by-epoch encoding. -/
theorem packetBytes_encode_of_stamps {pkts : List Packet} {K : List KexOutput} {seq : Nat → Nat}
    (hgood : ∀ i (hi : i < pkts.length), ∃ s,
      epochAt toyPrims .s2c K (epochIdxExcept [] (msgsOf pkts) i) = some s ∧
      stampState pkts[i] = some s)
    (hseq : ∀ i (hi : i < pkts.length), pkts[i].sequence.toNat = seq i) :
    packetBytes pkts = encodeSeq seq (epochAt toyPrims .s2c K) (msgsOf pkts) := by
  set ES := epochAt toyPrims .s2c K
  set msgs := msgsOf pkts
  have hml : msgs.length = pkts.length := by simp [msgs, msgsOf]
  have hgetD : ∀ i (hi : i < pkts.length), msgs.getD i [] = encodeMsg pkts[i].message := by
    intro i hi
    simp [msgs, msgsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  -- The bytes are the encoding of the payloads under the epochs.
  have hbytes : packetBytes pkts = encodeSeq seq ES msgs := by
    have hES : ∀ e s, ES e = some s → s.iv.length = s.cipher.ivLen := fun _ _ h => epochAt_iv h
    rw [encodeSeq_pieces seq ES hES msgs (fun i hi => by
      obtain ⟨s, hs, _⟩ := hgood i (by omega); exact ⟨s, hs⟩)]
    unfold packetBytes
    rw [goodLen_full (fun i hi => by obtain ⟨s, _, h⟩ := hgood i hi; simp [h]), ← hml]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    have hi : i < pkts.length := by have := List.mem_range.mp hi; omega
    obtain ⟨s, hs, hst⟩ := hgood i hi
    have hU : ∀ j, j < pkts.length → epochIdxExcept [] msgs j = epochIdxExcept [] msgs i →
        unencW pkts j = encU ES msgs j := by
      intro j hj hje
      obtain ⟨s', hs', hst'⟩ := hgood j hj
      simp only [unencW, List.getElem?_eq_getElem hj, hst', encU, hs', hgetD j hj]
    have hpick : pick (rangeMap msgs.length (encU ES msgs)) (priorIdx [] msgs i) =
        (priorIdx [] msgs i).map (unencW pkts) := by
      unfold pick
      rw [List.filterMap_eq_map_iff_forall_eq_some]
      intro j hj
      obtain ⟨hji, hje⟩ := mem_priorIdx.mp hj
      rw [hU j (by omega) hje]
      simp [rangeMap, show j < msgs.length by omega]
    simp only [pieceW, List.getElem?_eq_getElem hi, hst, piece, hs, hpick,
      getD_rangeMap (show i < msgs.length by omega), encMSeq, hU i hi rfl, hseq i hi]
    rfl
  exact hbytes

/-- The writer's packet bytes are the protocol's direction when the stamps
are the epochs of some key exchange outputs. -/
theorem packetBytes_ok {peer : Limits} {pkts : List Packet} {wire : Bytes}
    (hw : Interface.SentWire toyPrims peer pkts wire) :
    Interface.SentWire toyPrims peer pkts (packetBytes pkts) := by
  obtain ⟨strict, K, hep, hseq, hdir, hstamp⟩ := hw
  refine ⟨strict, K, hep, hseq, ?_, hstamp⟩
  rw [packetBytes_encode_of_stamps (stamps_good hep hdir hstamp)
    (fun i hi => hseq i pkts[i] (List.getElem?_eq_getElem hi))]
  apply encodeSeq_ok

  intro i hi
  obtain ⟨_, _, _, _, _, _, h4, _⟩ := hdir
  obtain ⟨s, hs, hz, hne, hpl, hsp⟩ := h4 i hi
  refine ⟨s, hs, ?_, hpl, ?_⟩
  · rcases hne with h | h
    · simp at h
    · exact h
  · obtain ⟨hle, hfit, hml', hsmall⟩ := unencOf_le hz hsp
    exact ⟨by rw [← hml']; omega, by omega⟩

/-- RFC 4253 sections 4.2, 6: outputs that some bytes carry are written as
such bytes. -/
theorem write_ok (peer : Limits) (outs : List TransportOutput)
    (h : ∃ wire, Interface.Transmits toyPrims peer outs wire) :
    Interface.Transmits toyPrims peer outs (writeOuts outs) := by
  obtain ⟨wire, h⟩ := h
  rcases h with ⟨pre, closed, rfl, hl, rfl⟩ | ⟨pre, v, pkts, closed, greeting, packets, rfl, rfl, hg, hs⟩
  · left
    refine ⟨pre, closed, rfl, hl, ?_⟩
    unfold writeOuts
    rw [prePart_lines pre _ (by cases closed <;> simp)]
    cases closed <;> simp
  · right
    refine ⟨pre, v, pkts, closed, (pre.map (· ++ [13, 10])).flatten ++ greet v, packetBytes pkts,
      rfl, ?_, greet_ok hg, packetBytes_ok hs⟩
    unfold writeOuts
    rw [List.append_assoc, List.append_assoc, prePart_lines pre _ (by simp), List.singleton_append]
    simp only [pktPart_packets, List.append_assoc]

end SshSpec.Satisfiable
