import SshSatisfiable.Write

/-! The conflict found in the former `Interface.SentWire`.

`LegacySentWire` and `LegacyTransmits` are the definitions as they stood
before the spec change: a packet's material had to be the key epoch its
stamp names, but nothing tied the stamp to the NEWKEYS packets before it.
RFC 4253 section 7.3: NEWKEYS "is sent with the old keys and algorithms.
All messages sent after this message MUST use the new keys and
algorithms."

The counterexample: after the identification, NEWKEYS, then IGNORE, both
stamped with epoch 0 and no keys. The IGNORE is sent after NEWKEYS, so
`SendDirectionOk` encrypts it with epoch 1's keys, which these outputs
leave open. A third packet stamped with epoch 1 fixes them: with cipher
"none" in one extension and with ARCFOUR in another. The bytes written for
the first three outputs would have to begin the IGNORE packet with its
plain length byte, 0, and also with that byte under the ARCFOUR key
stream, which is not 0. So no `write` meets both `write` and
`writePrefix` (`legacy_write_conflict`). The fixed `SentWire` rejects the
counterexample (`fixed_rejects`). -/

namespace SshSpec.Satisfiable.Conflict

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable

/-- `Interface.Transmits` over a packet rule `SW`. -/
def TransmitsWith (SW : List Packet → Bytes → Prop) (outs : List TransportOutput) (wire : Bytes) :
    Prop :=
  (∃ (pre : List Bytes) (closed : Bool),
    outs = pre.map .preamble ++ (if closed then [.close] else []) ∧
    (∀ l ∈ pre, ¬ Ssh.startsWithSSH l ∧ ¬ l.contains 10) ∧
    wire = (pre.map (fun l => l ++ [13, 10])).flatten) ∨
  ∃ (pre : List Bytes) (v : Identification) (pkts : List Packet) (closed : Bool)
    (greeting packets : Bytes),
    outs = pre.map .preamble ++ [.identification v] ++ pkts.map .packet ++
      (if closed then [.close] else []) ∧
    wire = greeting ++ packets ∧
    Ssh.ServerGreetingSendValid (pre.map (fun l => (l, true))) v greeting ∧
    SW pkts packets

/-- `Interface.SentWire` before the change. -/
def LegacySentWire (P : Ssh.Prims) (peer : Ssh.Limits) (pkts : List Packet) (wire : Bytes) : Prop :=
  ∃ kexes : List Ssh.KexOutput,
    (∀ p ∈ pkts, epochOf p.material .s2c = Ssh.epochAt P .s2c kexes p.epoch) ∧
    (∀ i p, pkts[i]? = some p → p.sequence.toNat = Ssh.seqNo i) ∧
    Ssh.SendDirectionOk P .s2c kexes peer (pkts.map (fun p => Ssh.encodeMsg p.message)) wire

/-- `Interface.Transmits` before the change. -/
def LegacyTransmits (P : Ssh.Prims) (peer : Ssh.Limits) (outs : List TransportOutput) (wire : Bytes) :
    Prop :=
  TransmitsWith (LegacySentWire P peer) outs wire

theorem transmits_eq (P : Ssh.Prims) (peer : Ssh.Limits) :
    Interface.Transmits P peer = TransmitsWith (Interface.SentWire P peer) := rfl

/-! ## The outputs -/

def ident : Identification := ⟨nm "2.0", nm "toy", none⟩

def pk0 : Packet := ⟨.newkeys, 0, 0, none⟩
def pk1 : Packet := ⟨.ignore [], 1, 0, none⟩

/-- Algorithms with the server-to-client cipher `cipher`. -/
def negWith (cipher : String) : Negotiated :=
  ⟨nm "diffie-hellman-group14-sha1", nm "ssh-rsa", nm "none", nm cipher, nm "none", nm "none",
    nm "none", nm "none"⟩

def kexWith (cipher : String) : List KexOutput := [⟨negWith cipher, 1, []⟩]

/-- The material of epoch 1 for `kexWith cipher`, with the keys of
RFC 4253 section 7.2. -/
def matWith (hash : Bytes → Bytes) (cipher : String) (ivLen keyLen : Nat) : Material :=
  ⟨negWith cipher, ⟨[], [], []⟩,
    ⟨Ssh.deriveKey hash 1 [] 66 [] ivLen, Ssh.deriveKey hash 1 [] 68 [] keyLen,
      Ssh.deriveKey hash 1 [] 70 [] 0⟩⟩

def matNone : Material := matWith toyPrims.sha1 "none" 0 0
def matArc : Material := matWith toyPrims.sha1 "arcfour" 0 16

def pk2 (m : Material) : Packet := ⟨.ignore [], 2, 1, some m⟩

def outs1 : List TransportOutput := [.identification ident, .packet pk0, .packet pk1]
def outs2 (m : Material) : List TransportOutput := outs1 ++ [.packet (pk2 m)]

theorem dh14 : dhGroupOf (nm "diffie-hellman-group14-sha1") = some group14 := by
  unfold dhGroupOf
  simp only [show ¬ nm "diffie-hellman-group14-sha1" = nm "diffie-hellman-group1-sha1" by decide,
    ite_false, ite_true]

theorem cipherNone : cipherAlgOf (nm "none") = some .none := by decide
theorem cipherArc : cipherAlgOf (nm "arcfour") = some .arcfour := by decide
theorem macNone : macAlgOf (nm "none") = some .none := by decide
theorem compNone : compAlgOf (nm "none") = some .none := by decide

/-- Stated for any primitives, so that checking it never computes a hash. -/
theorem epoch1_none_any (P : Ssh.Prims) :
    epochOf (some (matWith P.sha1 "none" 0 0)) .s2c = Ssh.epochAt P .s2c (kexWith "none") 1 := by
  simp [Interface.epochOf, epochAt, kexWith, epochFromKex, kexHashOf, dh14, negWith, matWith, Ssh.group14, HashAlg.run,
    dirAlgNames, dirLetters, cipherNone, macNone, compNone, CipherAlg.ivLen, CipherAlg.keyLen,
    MacAlg.keyLen, ivS2C, encKeyS2C, macKeyS2C]

theorem epoch1_arc_any (P : Ssh.Prims) :
    epochOf (some (matWith P.sha1 "arcfour" 0 16)) .s2c = Ssh.epochAt P .s2c (kexWith "arcfour") 1 := by
  simp [Interface.epochOf, epochAt, kexWith, epochFromKex, kexHashOf, dh14, negWith, matWith, Ssh.group14, HashAlg.run,
    dirAlgNames, dirLetters, cipherArc, macNone, compNone, CipherAlg.ivLen, CipherAlg.keyLen,
    MacAlg.keyLen, ivS2C, encKeyS2C, macKeyS2C]

theorem epoch1_none : epochOf (some matNone) .s2c = Ssh.epochAt toyPrims .s2c (kexWith "none") 1 :=
  epoch1_none_any toyPrims

theorem epoch1_arc : epochOf (some matArc) .s2c = Ssh.epochAt toyPrims .s2c (kexWith "arcfour") 1 :=
  epoch1_arc_any toyPrims

theorem stateNone_any (h : Bytes → Bytes) :
    epochOf (some (matWith h "none" 0 0)) .s2c = some ⟨.none, .none, .none,
      Ssh.deriveKey h 1 [] 66 [] 0, Ssh.deriveKey h 1 [] 68 [] 0, Ssh.deriveKey h 1 [] 70 [] 0⟩ := by
  simp [Interface.epochOf, negWith, matWith, dirAlgNames, cipherNone, macNone, compNone]

theorem stateArc_any (h : Bytes → Bytes) :
    epochOf (some (matWith h "arcfour" 0 16)) .s2c = some ⟨.arcfour, .none, .none,
      Ssh.deriveKey h 1 [] 66 [] 0, Ssh.deriveKey h 1 [] 68 [] 16, Ssh.deriveKey h 1 [] 70 [] 0⟩ := by
  simp [Interface.epochOf, negWith, matWith, dirAlgNames, cipherArc, macNone, compNone]

/-- The ARCFOUR key stream of epoch 1 starts with a nonzero byte. -/
theorem arc_first : ∃ b, (toyStream (Ssh.deriveKey toyPrims.sha1 1 [] 68 [] 16) 1) = [b] ∧ b ≠ 0 := by
  refine ⟨_, rfl, ?_⟩
  decide

theorem ident_valid : ident.SendValid :=
  ⟨rfl, by decide, by simp [ident], by decide⟩

theorem greeting_ident : ServerGreetingSendValid [] ident (identLine ident) :=
  Or.inl ⟨ident_valid, by simp, by simp⟩

/-- The example's bytes carry the three or four packets under `K`. -/
theorem legacy_sent {K : List KexOutput} {pkts : List Packet}
    (hep : ∀ p ∈ pkts, epochOf p.material .s2c = Ssh.epochAt toyPrims .s2c K p.epoch)
    (hseq : ∀ i p, pkts[i]? = some p → p.sequence.toNat = Ssh.seqNo i)
    (hall : ∀ i, i < pkts.length → ∃ s,
      Ssh.epochAt toyPrims .s2c K (epochIdxExcept [] (msgsOf pkts) i) = some s)
    (hsmall : ∀ p ∈ pkts, (encodeMsg p.message).length ≤ 100 ∧ encodeMsg p.message ≠ []) :
    LegacySentWire toyPrims defaultPeerLimits pkts (encode (epochAt toyPrims .s2c K) (msgsOf pkts)) := by
  refine ⟨K, hep, hseq, encode_ok _ _ _ _ ?_⟩
  intro i hi
  have hi' : i < pkts.length := by simpa [msgsOf] using hi
  obtain ⟨s, hs⟩ := hall i hi'
  have hg : (pkts.map (fun p => encodeMsg p.message)).getD i [] = encodeMsg pkts[i].message := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  obtain ⟨h100, hne⟩ := hsmall pkts[i] (List.getElem_mem hi')
  have h1 := unencOf_small s (encodeMsg pkts[i].message)
  have h2 := macLen_small s
  refine ⟨s, hs, ?_, ?_, ?_, ?_⟩
  · rw [hg]; exact hne
  · rw [hg]; simp [defaultPeerLimits]; omega
  · rw [hg]; simp [defaultPeerLimits]; omega
  · rw [hg]; omega

theorem outs1_legacy : ∃ wire, LegacyTransmits toyPrims defaultPeerLimits outs1 wire := by
  refine ⟨identLine ident ++ encode (epochAt toyPrims .s2c (kexWith "none")) (msgsOf [pk0, pk1]),
    Or.inr ⟨[], ident, [pk0, pk1], false, identLine ident, _, rfl, rfl, greeting_ident, ?_⟩⟩
  apply legacy_sent
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · intro i p hp
    match i, hp with
    | 0, hp => simp at hp; subst hp; rfl
    | 1, hp => simp at hp; subst hp; rfl
  · intro i hi
    match i, hi with
    | 0, _ => exact ⟨_, rfl⟩
    | 1, _ => exact ⟨_, rfl⟩
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide

theorem outs2_legacy (m : Material) (cipher : String)
    (hm : epochOf (some m) .s2c = Ssh.epochAt toyPrims .s2c (kexWith cipher) 1)
    (hs : ∃ s, Ssh.epochAt toyPrims .s2c (kexWith cipher) 1 = some s) :
    ∃ wire, LegacyTransmits toyPrims defaultPeerLimits (outs2 m) wire := by
  refine ⟨identLine ident ++ encode (epochAt toyPrims .s2c (kexWith cipher)) (msgsOf [pk0, pk1, pk2 m]),
    Or.inr ⟨[], ident, [pk0, pk1, pk2 m], false, identLine ident, _, rfl, rfl, greeting_ident, ?_⟩⟩
  apply legacy_sent
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rfl
    · rfl
    · exact hm
  · intro i p hp
    match i, hp with
    | 0, hp => simp at hp; subst hp; rfl
    | 1, hp => simp at hp; subst hp; rfl
    | 2, hp => simp at hp; subst hp; rfl
  · intro i hi
    match i, hi with
    | 0, _ => exact ⟨_, rfl⟩
    | 1, _ => exact hs
    | 2, _ => exact hs
  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · decide
    · decide
    · show (encodeMsg (Msg.ignore [])).length ≤ 100 ∧ encodeMsg (Msg.ignore []) ≠ []
      decide

/-! ## What any written bytes look like -/

theorem map_packet_inj : ∀ (a b : List Packet) (ca cb : Bool),
    a.map TransportOutput.packet ++ (if ca then [.close] else []) =
      b.map TransportOutput.packet ++ (if cb then [.close] else []) → a = b
  | [], [], _, _, _ => rfl
  | [], q :: b, ca, cb, h => by cases ca <;> simp at h
  | p :: a, [], ca, cb, h => by cases cb <;> simp at h
  | p :: a, q :: b, ca, cb, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, TransportOutput.packet.injEq] at h
    rw [h.1, map_packet_inj a b ca cb h.2]

/-- Bytes that carry the identification and packets `pkts` are the
identification line, then bytes for which `SW` holds. -/
theorem shape {SW : List Packet → Bytes → Prop} {pkts : List Packet} {wire : Bytes}
    (h : TransmitsWith SW (.identification ident :: pkts.map .packet) wire) :
    ∃ packets, wire = identLine ident ++ packets ∧ SW pkts packets := by
  rcases h with ⟨pre, closed, hout, _, _⟩ | ⟨pre, v, pkts', closed, greeting, packets, hout, rfl, hg, hsw⟩
  · cases pre with
    | nil => cases closed <;> simp at hout
    | cons l pre => simp at hout
  · cases pre with
    | cons l pre => simp at hout
    | nil =>
      simp only [List.map_nil, List.nil_append, List.cons_append,
        List.cons.injEq, TransportOutput.identification.injEq] at hout
      obtain ⟨rfl, hrest⟩ := hout
      have := map_packet_inj pkts pkts' false closed (by simpa using hrest)
      subst this
      refine ⟨packets, ?_, hsw⟩
      rcases hg with ⟨_, _, hw⟩ | ⟨hp, _⟩
      · rw [hw]; simp
      · exact absurd hp (by decide)

/-! ## The conflict -/

theorem take_one_beNat {L : Nat} (h : L < 2 ^ 24) : (beNat 4 L).take 1 = [0] := by
  have hd : L / 16777216 = 0 := Nat.div_eq_of_lt (by omega)
  simp [beNat, Wire.beBytes, Wire.byte, hd]

/-- What a written direction for NEWKEYS then IGNORE starts with: the
unencrypted NEWKEYS packet, then the IGNORE packet encrypted with epoch 1's
cipher. -/
theorem written_start {K : List KexOutput} {pay : List Bytes} {w : Bytes}
    (hpay : pay.take 2 = [encodeMsg .newkeys, encodeMsg (.ignore [])])
    (h : SendDirectionOk toyPrims .s2c K defaultPeerLimits pay w) :
    ∃ s u0 c0 pad0 u1 m1 rest, epochAt toyPrims .s2c K 1 = some s ∧
      u0 = unencryptedPacket c0 pad0 ∧ 8 ≤ u0.length ∧ 1 + c0.length + pad0.length < 2 ^ 32 ∧
      cipherBlk s.cipher ∣ u1.length ∧ u1.length ≤ 35000 ∧ 8 ≤ u1.length ∧
      (∃ c pad, u1 = unencryptedPacket c pad) ∧
      w = u0 ++ ((s.cipherOf toyPrims).encrypt u1 ++ m1) ++ rest := by
  have hl : 2 ≤ pay.length := by
    have := congrArg List.length hpay
    simp at this; omega
  obtain ⟨c, U, M, hc, hU, hM, hp, rfl⟩ := dw_packets (fun _ _ _ _ _ _ h => sendPacket_recv h)
    h
  have hpay0 : pay[0]? = some [21] := by
    have := congrArg (·[0]?) hpay
    simp only [List.getElem?_take, show (0 : Nat) < 2 by omega, ite_true] at this
    rw [this]; rfl
  have hpay1 : pay[1]? = some (encodeMsg (.ignore [])) := by
    have := congrArg (·[1]?) hpay
    simp only [List.getElem?_take, show (1 : Nat) < 2 by omega, ite_true] at this
    rw [this]; rfl
  have he0 : epochIdxExcept [] pay 0 = 0 := by simp [epochIdxExcept]
  have he1 : epochIdxExcept [] pay 1 = 1 := by
    simp [epochIdxExcept, Nat.min_eq_left (show 1 ≤ pay.length by omega), List.range_one, hpay0]
  have hpr1 : priorIdx [] pay 1 = [] := by
    simp [priorIdx, List.range_one, he0, he1]
  have hpr0 : priorIdx [] pay 0 = [] := by simp [priorIdx]
  rw [dw_pieces hU hM (fun i hi => by obtain ⟨s, hs, _, hr⟩ := hp i hi; exact ⟨s, hs, _, hr⟩)]
  obtain ⟨s0, hs0, _, hr0⟩ := hp 0 (by omega)
  obtain ⟨s1, hs1, _, hr1⟩ := hp 1 (by omega)
  rw [he0] at hs0
  rw [he1] at hs1
  simp only [epochAt, Option.some.injEq] at hs0
  subst hs0
  obtain ⟨pad0, hu0, _, hfit0, _, h80, _, hm0⟩ := recvPacket_facts hr0
  obtain ⟨pad1, hu1, _, _, _, h81, hal1, _⟩ := recvPacket_facts hr1
  obtain ⟨_, _, _, _, _, _, _, hmax1⟩ := hr1
  obtain ⟨rest, hrest⟩ := flatten_range_prefix (piece (epochAt toyPrims .s2c K) [] pay U M) hl
  refine ⟨s1, U.getD 0 [], c.getD 0 [], pad0, U.getD 1 [], M.getD 1 [], rest, hs1, hu0, h80, hfit0,
    hal1, by simp only [defaultPeerLimits] at hmax1; omega, h81, ⟨_, _, hu1⟩, ?_⟩
  rw [← hrest]
  have hm0' : M.getD 0 [] = [] := by rw [hm0]; rfl
  have hp0 : piece (epochAt toyPrims .s2c K) [] pay U M 0 = U.getD 0 [] := by
    simp only [piece, he0, hpr0, epochAt, pick, List.filterMap_nil, List.flatten_nil,
      List.nil_append, List.length_nil, List.drop_zero, hm0', List.append_nil]
    rfl
  have hp1 : piece (epochAt toyPrims .s2c K) [] pay U M 1 =
      (s1.cipherOf toyPrims).encrypt (U.getD 1 []) ++ M.getD 1 [] := by
    simp only [piece, he1, hs1, hpr1, pick, List.filterMap_nil, List.flatten_nil,
      List.nil_append, List.length_nil, List.drop_zero]
  show ((List.range 2).map _).flatten ++ rest = _
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil,
    List.cons_append, hp0, hp1, List.append_assoc]

/-- Bytes that begin with an unencrypted packet determine it. -/
theorem packet_prefix_cancel {c0 pad0 c1 pad1 b d : Bytes}
    (h0 : 1 + c0.length + pad0.length < 2 ^ 32) (h1 : 1 + c1.length + pad1.length < 2 ^ 32)
    (h : unencryptedPacket c0 pad0 ++ b <+: unencryptedPacket c1 pad1 ++ d) :
    unencryptedPacket c0 pad0 = unencryptedPacket c1 pad1 ∧ b <+: d := by
  have hhead : ∀ (c pad rest : Bytes), (unencryptedPacket c pad ++ rest).take 4 =
      beNat 4 (1 + c.length + pad.length) := by
    intro c pad rest
    simp only [unencryptedPacket, List.append_assoc]
    rw [List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  have h4 := take_of_prefix h (L := 4) (by simp [length_unencryptedPacket]; omega)
  rw [hhead, hhead] at h4
  have hl := beNat_inj (by omega) (by omega) h4
  have hlen : (unencryptedPacket c0 pad0).length = (unencryptedPacket c1 pad1).length := by
    simp only [length_unencryptedPacket]; omega
  obtain ⟨t, ht⟩ := h
  obtain ⟨e1, e2⟩ := List.append_inj (by rw [← List.append_assoc]; exact ht) hlen
  exact ⟨e1, ⟨t, e2⟩⟩

/-- The former `write` and `writePrefix` cannot both hold, for any writer. -/
theorem legacy_write_conflict (write : List TransportOutput → Bytes)
    (hw : ∀ outs, (∃ wire, LegacyTransmits toyPrims defaultPeerLimits outs wire) →
      LegacyTransmits toyPrims defaultPeerLimits outs (write outs))
    (hp : ∀ outs more, write outs <+: write (outs ++ more)) : False := by
  -- The bytes for the three outputs.
  obtain ⟨P1, hP1, ⟨K0, _, _, hd0⟩⟩ := shape (SW := LegacySentWire toyPrims defaultPeerLimits)
    (pkts := [pk0, pk1]) (hw outs1 outs1_legacy)
  obtain ⟨s0, u0, c0, pad0, u1, m1, rest1, _, hu0, _, hfit0, _, _, h8u1, _, hP1eq⟩ :=
    written_start rfl hd0
  -- The bytes after each extension.
  have ext : ∀ (m : Material) (cipher : String),
      epochOf (some m) .s2c = Ssh.epochAt toyPrims .s2c (kexWith cipher) 1 →
      (∃ s, Ssh.epochAt toyPrims .s2c (kexWith cipher) 1 = some s) →
      ∃ s u1' m1' rest, epochOf (some m) .s2c = some s ∧ u1'.length ≤ 35000 ∧ 8 ≤ u1'.length ∧
        cipherBlk s.cipher ∣ u1'.length ∧ (∃ c pad, u1' = unencryptedPacket c pad) ∧
        (s0.cipherOf toyPrims).encrypt u1 ++ m1 <+: (s.cipherOf toyPrims).encrypt u1' ++ m1' ++ rest := by
    intro m cipher hm hs
    obtain ⟨P2, hP2, ⟨K2, hep2, _, hd2⟩⟩ := shape (SW := LegacySentWire toyPrims defaultPeerLimits)
      (pkts := [pk0, pk1, pk2 m]) (hw (outs2 m) (outs2_legacy m cipher hm hs))
    obtain ⟨s2, u0', c0', pad0', u1', m1', rest2, hs2, hu0', _, hfit0', hal', hle', h8', ⟨cc, pp, hcc⟩,
      hP2eq⟩ := written_start rfl hd2
    have hpre := hp outs1 [.packet (pk2 m)]
    rw [hP1, show outs1 ++ [.packet (pk2 m)] = outs2 m from rfl, hP2] at hpre
    have hpre' := (List.prefix_append_right_inj _).mp hpre
    rw [hP1eq, hP2eq, hu0, hu0'] at hpre'
    simp only [List.append_assoc] at hpre'
    obtain ⟨_, hrest⟩ := packet_prefix_cancel hfit0 hfit0' hpre'
    have hst : epochOf (some m) .s2c = some s2 := by
      have e : epochOf (pk2 m).material .s2c = epochAt toyPrims .s2c K2 (pk2 m).epoch :=
        hep2 (pk2 m) (by simp)
      exact e.trans hs2
    refine ⟨s2, u1', m1', rest2, hst, hle', h8', hal', ⟨cc, pp, hcc⟩, ?_⟩
    exact (List.prefix_append _ rest1).trans (by simpa [List.append_assoc] using hrest)
  have hlen1 : ((s0.cipherOf toyPrims).encrypt u1).length = u1.length :=
    (epoch_streamFacts s0 (epochAt_iv (by assumption))).len u1 (by assumption)
  have first : ∀ {s : EpochState} {u m rest : Bytes}, 8 ≤ u.length →
      ((s.cipherOf toyPrims).encrypt u).length = u.length →
      (s0.cipherOf toyPrims).encrypt u1 ++ m1 <+: (s.cipherOf toyPrims).encrypt u ++ m ++ rest →
      ((s0.cipherOf toyPrims).encrypt u1).take 1 = ((s.cipherOf toyPrims).encrypt u).take 1 := by
    intro s u m rest h8 hl h
    have e := take_of_prefix h (L := 1) (by simp; omega)
    rw [List.take_append_of_le_length (by omega), List.append_assoc,
      List.take_append_of_le_length (by omega)] at e
    exact e
  have lenbyte : ∀ {c pad : Bytes}, (unencryptedPacket c pad).length ≤ 35000 →
      (unencryptedPacket c pad).take 1 = [0] := by
    intro c pad h
    rw [length_unencryptedPacket] at h
    simp only [unencryptedPacket, List.append_assoc]
    rw [List.take_append_of_le_length (by simp)]
    exact take_one_beNat (by omega)
  -- Under cipher "none" the IGNORE packet starts with its length byte, 0.
  obtain ⟨sN, uN, mN, restN, hsN, hleN, h8N, _, ⟨cN, pN, hN⟩, hpreN⟩ :=
    ext matNone "none" epoch1_none ⟨_, rfl⟩
  have eN : epochOf (some matNone) .s2c = some ⟨.none, .none, .none,
      Ssh.deriveKey toyPrims.sha1 1 [] 66 [] 0, Ssh.deriveKey toyPrims.sha1 1 [] 68 [] 0,
      Ssh.deriveKey toyPrims.sha1 1 [] 70 [] 0⟩ := stateNone_any toyPrims.sha1
  rw [eN] at hsN
  cases hsN
  have hN0 := first h8N rfl hpreN
  rw [show ((EpochState.cipherOf toyPrims ⟨.none, .none, .none, _, _, _⟩).encrypt uN) = uN from rfl,
    hN, lenbyte (by rw [← hN]; exact hleN)] at hN0
  -- Under ARCFOUR it starts with that byte under the key stream.
  obtain ⟨sA, uA, mA, restA, hsA, hleA, h8A, _, ⟨cA, pA, hA⟩, hpreA⟩ :=
    ext matArc "arcfour" epoch1_arc ⟨_, rfl⟩
  have eA : epochOf (some matArc) .s2c = some ⟨.arcfour, .none, .none,
      Ssh.deriveKey toyPrims.sha1 1 [] 66 [] 0, Ssh.deriveKey toyPrims.sha1 1 [] 68 [] 16,
      Ssh.deriveKey toyPrims.sha1 1 [] 70 [] 0⟩ := stateArc_any toyPrims.sha1
  rw [eA] at hsA
  cases hsA
  have hA0 := first h8A (by simp [EpochState.cipherOf, CipherAlg.cipher, toyPrims]) hpreA
  obtain ⟨b, hb, hb0⟩ := arc_first
  have harc : ((EpochState.cipherOf toyPrims ⟨.arcfour, .none, .none,
      Ssh.deriveKey toyPrims.sha1 1 [] 66 [] 0, Ssh.deriveKey toyPrims.sha1 1 [] 68 [] 16,
      Ssh.deriveKey toyPrims.sha1 1 [] 70 [] 0⟩).encrypt uA).take 1 = [b] := by
    show (xorBytes uA (toyStream (Ssh.deriveKey toyPrims.sha1 1 [] 68 [] 16) uA.length)).take 1 = [b]
    rw [xorBytes_take, toyStream_take _ (by omega), hb, hA, lenbyte (by rw [← hA]; exact hleA)]
    simp [xorBytes]
  rw [harc, hN0] at hA0
  simp at hA0
  exact hb0 hA0.symm

/-! ## The fixed spec rejects the counterexample -/

/-- After the change, the outputs of the counterexample are not
transmittable: their IGNORE packet follows NEWKEYS but is stamped with
epoch 0. -/
theorem fixed_rejects (peer : Limits) (more : List Packet) :
    ¬ ∃ wire, Interface.Transmits toyPrims peer
      (.identification ident :: ([pk0, pk1] ++ more).map .packet) wire := by
  rintro ⟨wire, h⟩
  rw [transmits_eq] at h
  obtain ⟨_, _, ⟨_, _, _, _, hstamp⟩⟩ := shape h
  have := hstamp 1 pk1 (by simp)
  simp [pk1, epochIdx, pk0, encodeMsg] at this

theorem fixed_rejects_outs1 (peer : Limits) :
    ¬ ∃ wire, Interface.Transmits toyPrims peer outs1 wire :=
  fixed_rejects peer []

theorem fixed_rejects_outs2 (peer : Limits) (m : Material) :
    ¬ ∃ wire, Interface.Transmits toyPrims peer (outs2 m) wire :=
  fixed_rejects peer [pk2 m]

#print axioms legacy_write_conflict
#print axioms fixed_rejects_outs1
#print axioms fixed_rejects_outs2

end SshSpec.Satisfiable.Conflict
