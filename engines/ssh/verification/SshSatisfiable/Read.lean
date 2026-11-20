import SshSatisfiable.Wire

/-! The example's reader: the payloads of the client-to-server packets.

Under the example's primitives a direction's bytes determine its packets:
two lists of payloads that some prefixes of the same bytes carry, under the
same key epochs, are one a prefix of the other (`recv_comparable`). The
first four bytes of a packet, decrypted, give its length; its MAC follows
from its sequence number and bytes; its payload follows from its padding
length byte; decompression is a function. The reader delivers the longest
list of payloads that some prefix of the bytes carries (`parse`), which is
the parse of the packets one by one. -/

namespace SshSpec.Satisfiable

open Ssh

variable {strict : Strict}

/-! ## Packets a receiver accepts -/

theorem sendPacket_recv {f : Framing} {limit seq : Nat} {payload unenc mac : Bytes}
    (h : SendPacket f limit seq payload unenc mac) : RecvPacketForm f limit seq payload unenc mac := by
  obtain ⟨padding, _, h255, halign, _, hfit, hu, hm, hml, hmax⟩ := h
  exact ⟨padding, h255, halign, hfit, hu, hm, hml, hmax⟩

theorem directionWire_send_recv {dir : Dir} {K : List KexOutput} {L : Limits} {pay : List Bytes}
    {w : Bytes} {ig : List Nat} {ae : Bool}
    (h : DirectionWire SendPacket toyPrims dir K L pay w ig ae strict) :
    DirectionWire RecvPacketForm toyPrims dir K L pay w ig ae strict := by
  obtain ⟨comp, unencs, macs, h1, h2, h3, h4, h5⟩ := h
  refine ⟨comp, unencs, macs, h1, h2, h3, fun i hi => ?_, h5⟩
  obtain ⟨s, hs, hz, hae, hpl, hp⟩ := h4 i hi
  exact ⟨s, hs, hz, hae, hpl, sendPacket_recv hp⟩

theorem length_unencryptedPacket (c pad : Bytes) :
    (unencryptedPacket c pad).length = 5 + c.length + pad.length := by
  simp [unencryptedPacket]; omega

/-- What the reader uses of an accepted packet. -/
theorem recvPacket_facts {s : EpochState} {limit seq : Nat} {c u m : Bytes}
    (h : RecvPacketForm (s.framing toyPrims) limit seq c u m) :
    ∃ pad : Bytes, u = unencryptedPacket c pad ∧ pad.length ≤ 255 ∧
      1 + c.length + pad.length < 2 ^ 32 ∧ u.length = 5 + c.length + pad.length ∧
      8 ≤ u.length ∧ cipherBlk s.cipher ∣ u.length ∧ m = (s.framing toyPrims).mac seq u := by
  obtain ⟨pad, h255, halign, hfit, hu, hm, _, _⟩ := h
  have hlen : u.length = 5 + c.length + pad.length := by rw [hu, length_unencryptedPacket]
  have hal : max s.cipher.framingBlock 8 ∣ u.length := by
    rw [hlen]; exact Nat.dvd_of_mod_eq_zero halign
  refine ⟨pad, hu, h255, hfit, hlen, ?_, Nat.dvd_trans (cipherBlk_dvd_align s.cipher) hal, hm⟩
  obtain ⟨k, hk⟩ := hal
  have : 0 < k := by
    rcases k with _ | k
    · omega
    · omega
  have : 8 ≤ max s.cipher.framingBlock 8 := le_max_right _ _
  calc 8 ≤ max s.cipher.framingBlock 8 := this
    _ ≤ max s.cipher.framingBlock 8 * k := Nat.le_mul_of_pos_right _ (by omega)
    _ = u.length := hk.symm

theorem compress_inj {z : CompAlg} {pi po pi' po' : List Bytes} {i i' o : Bytes}
    (h : CompressOk toyPrims z pi po i o) (h' : CompressOk toyPrims z pi' po' i' o) : i = i' := by
  cases z with
  | none => exact h.symm.trans h'
  | zlib =>
    change o = 0 :: i at h
    change o = 0 :: i' at h'
    rw [h] at h'
    exact (List.cons.inj h').2

/-- The per-packet content of a `DirectionWire` whose packet rule implies
`RecvPacketForm`, and its wire as `formula`. -/
theorem dw_packets {R : PacketRule} (hR : ∀ f l q c u m, R f l q c u m → RecvPacketForm f l q c u m)
    {dir : Dir} {K : List KexOutput} {L : Limits} {pay : List Bytes} {w : Bytes} {ig : List Nat}
    {ae : Bool} (h : DirectionWire R toyPrims dir K L pay w ig ae strict) :
    ∃ comp U M : List Bytes, comp.length = pay.length ∧ U.length = pay.length ∧
      M.length = pay.length ∧
      (∀ i < pay.length, ∃ s, epochAt toyPrims dir K (epochIdxExcept ig pay i) = some s ∧
        (∃ pi po, CompressOk toyPrims s.comp pi po (pay.getD i []) (comp.getD i [])) ∧
        RecvPacketForm (s.framing toyPrims) L.total (seqAt strict ig pay i) (comp.getD i [])
          (U.getD i []) (M.getD i [])) ∧
      w = formula (epochAt toyPrims dir K) ig pay U M := by
  obtain ⟨comp, U, M, h1, h2, h3, h4, h5⟩ := h
  refine ⟨comp, U, M, h1, h2, h3, fun i hi => ?_, h5⟩
  obtain ⟨s, hs, hz, _, _, hp⟩ := h4 i hi
  exact ⟨s, hs, ⟨_, _, hz⟩, hR _ _ _ _ _ _ hp⟩

/-- The wire of an accepted direction as its pieces. -/
theorem dw_pieces {dir : Dir} {K : List KexOutput} {L : Limits} {pay : List Bytes} {ig : List Nat}
    {U M : List Bytes} (hU : U.length = pay.length) (hM : M.length = pay.length)
    (hp : ∀ i < pay.length, ∃ s, epochAt toyPrims dir K (epochIdxExcept ig pay i) = some s ∧
      ∃ c q, RecvPacketForm (s.framing toyPrims) L.total q c (U.getD i []) (M.getD i [])) :
    formula (epochAt toyPrims dir K) ig pay U M =
      ((List.range pay.length).map (piece (epochAt toyPrims dir K) ig pay U M)).flatten := by
  apply formula_eq_pieces _ (fun _ _ h => epochAt_iv h) ig pay U M hU hM
  intro i hi
  obtain ⟨s, hs, c, q, hr⟩ := hp i hi
  obtain ⟨_, _, _, _, _, _, hal, _⟩ := recvPacket_facts hr
  exact ⟨s, hs, hal⟩

theorem flatten_range_prefix (f : Nat → Bytes) {m n : Nat} (h : m ≤ n) :
    ((List.range m).map f).flatten <+: ((List.range n).map f).flatten := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; exact List.prefix_refl _
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm; exact List.prefix_refl _
    · refine (ih (by omega)).trans ?_
      rw [List.range_succ, List.map_append, List.flatten_append]
      exact List.prefix_append _ _

theorem length_flatten_range_ge (f : Nat → Bytes) :
    ∀ n, (∀ i < n, 1 ≤ (f i).length) → n ≤ ((List.range n).map f).flatten.length
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append]
    have := length_flatten_range_ge f n (fun i hi => h i (by omega))
    have := h n (by omega)
    simp only [List.map_singleton, List.flatten_singleton]
    omega

theorem take_succ_getD (l : List Bytes) {k : Nat} (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k []] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem prefix_drop_of_append_prefix {a b W : Bytes} (h : a ++ b <+: W) : b <+: W.drop a.length := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rw [← ht, List.append_assoc, List.drop_left]

theorem take_of_prefix {x Y : Bytes} (h : x <+: Y) {L : Nat} (hL : L ≤ x.length) :
    x.take L = Y.take L := by
  obtain ⟨t, rfl⟩ := h
  rw [List.take_append_of_le_length hL]

theorem prefix_eq_take_of_length {x Y : Bytes} {n : Nat} (h : x <+: Y) (hl : x.length = n) :
    x = Y.take n := by
  rw [← hl]; exact List.prefix_iff_eq_take.mp h

/-! ## Two parses of the same bytes -/

/-- Two lists of payloads that prefixes of the same bytes carry, under the
same key epochs, are one a prefix of the other. -/
theorem recv_comparable {dir : Dir} {K : List KexOutput} {L : Limits} {ig : List Nat} {W : Bytes}
    {p1 p2 : List Bytes} {w1 w2 : Bytes}
    (h1 : DirectionWire RecvPacketForm toyPrims dir K L p1 w1 ig true strict)
    (h2 : DirectionWire RecvPacketForm toyPrims dir K L p2 w2 ig true strict)
    (hw1 : w1 <+: W) (hw2 : w2 <+: W) : p1 <+: p2 ∨ p2 <+: p1 := by
  obtain ⟨c1, U1, M1, hc1, hU1, hM1, hp1, rfl⟩ := dw_packets (fun _ _ _ _ _ _ h => h) h1
  obtain ⟨c2, U2, M2, hc2, hU2, hM2, hp2, rfl⟩ := dw_packets (fun _ _ _ _ _ _ h => h) h2
  set ES := epochAt toyPrims dir K with hESdef
  have hw1' := dw_pieces (L := L) hU1 hM1 (fun i hi => by
    obtain ⟨s, hs, _, hr⟩ := hp1 i hi; exact ⟨s, hs, _, _, hr⟩)
  have hw2' := dw_pieces (L := L) hU2 hM2 (fun i hi => by
    obtain ⟨s, hs, _, hr⟩ := hp2 i hi; exact ⟨s, hs, _, _, hr⟩)
  rw [hw1'] at hw1
  rw [hw2'] at hw2
  have claim : ∀ k, k ≤ min p1.length p2.length →
      p1.take k = p2.take k ∧ U1.take k = U2.take k ∧ M1.take k = M2.take k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk1 : k < p1.length := by omega
      have hk2 : k < p2.length := by omega
      obtain ⟨hp, hu, hm⟩ := ih (by omega)
      have he : epochIdxExcept ig p1 k = epochIdxExcept ig p2 k := by
        rw [← epochIdxExcept_take ig p1 (le_refl k), hp, epochIdxExcept_take ig p2 (le_refl k)]
      have hseq : seqAt strict ig p1 k = seqAt strict ig p2 k := by
        rw [← seqAt_take strict ig p1 (le_refl k), hp, seqAt_take strict ig p2 (le_refl k)]
      obtain ⟨s, hs1, ⟨pi1, po1, hz1⟩, hr1⟩ := hp1 k hk1
      obtain ⟨s', hs2, ⟨pi2, po2, hz2⟩, hr2⟩ := hp2 k hk2
      rw [← he, hs1] at hs2
      cases hs2
      have hprior : priorIdx ig p1 k = priorIdx ig p2 k := by
        rw [← priorIdx_take ig p1 (le_refl k), hp, priorIdx_take ig p2 (le_refl k)]
      have hpieces : ∀ i ∈ List.range k, piece ES ig p1 U1 M1 i = piece ES ig p2 U2 M2 i := by
        intro i hi
        have hi : i < k := List.mem_range.mp hi
        rw [← piece_take ES ig p1 U1 M1 hi, hp, hu, hm, piece_take ES ig p2 U2 M2 hi]
      have hO : ((List.range k).map (piece ES ig p1 U1 M1)).flatten =
          ((List.range k).map (piece ES ig p2 U2 M2)).flatten := by
        rw [List.map_congr_left hpieces]
      have hpre1 : ((List.range k).map (piece ES ig p1 U1 M1)).flatten ++
          piece ES ig p1 U1 M1 k <+: W := by
        refine List.IsPrefix.trans ?_ hw1
        have := flatten_range_prefix (piece ES ig p1 U1 M1) (show k + 1 ≤ p1.length by omega)
        rwa [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton] at this
      have hpre2 : ((List.range k).map (piece ES ig p2 U2 M2)).flatten ++
          piece ES ig p2 U2 M2 k <+: W := by
        refine List.IsPrefix.trans ?_ hw2
        have := flatten_range_prefix (piece ES ig p2 U2 M2) (show k + 1 ≤ p2.length by omega)
        rwa [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton] at this
      rw [← hO] at hpre2
      set O := ((List.range k).map (piece ES ig p1 U1 M1)).flatten
      have hq1 := prefix_drop_of_append_prefix hpre1
      have hq2 := prefix_drop_of_append_prefix hpre2
      -- The pieces.
      have hpickeq : pick U2 (priorIdx ig p2 k) = pick U1 (priorIdx ig p1 k) := by
        rw [← hprior]
        apply pick_congr
        intro i hi
        have hi : i < k := (mem_priorIdx.mp hi).1
        rw [← List.getElem?_take_of_lt hi, ← hu, List.getElem?_take_of_lt hi]
      set F := (pick U1 (priorIdx ig p1 k)).flatten with hF
      set u1 := U1.getD k []
      set u2 := U2.getD k []
      set m1 := M1.getD k []
      set m2 := M2.getD k []
      have hpc1 : piece ES ig p1 U1 M1 k =
          ((s.cipherOf toyPrims).encrypt (F ++ u1)).drop F.length ++ m1 := by
        simp only [piece, hs1]; rfl
      have hpc2 : piece ES ig p2 U2 M2 k =
          ((s.cipherOf toyPrims).encrypt (F ++ u2)).drop F.length ++ m2 := by
        simp only [piece, ← he, hs1, hpickeq]; rfl
      rw [hpc1] at hq1
      rw [hpc2] at hq2
      have hC := epoch_streamFacts s (epochAt_iv hs1)
      obtain ⟨pad1, hu1, hpad1, hfit1, hlen1, h8a, hal1, hm1⟩ := recvPacket_facts hr1
      obtain ⟨pad2, hu2, hpad2, hfit2, hlen2, h8b, hal2, hm2⟩ := recvPacket_facts hr2
      have hFal : cipherBlk s.cipher ∣ F.length := by
        apply dvd_flatten_length
        intro x hx
        obtain ⟨i, hi, hx⟩ := mem_pick hx
        obtain ⟨hik, hie⟩ := mem_priorIdx.mp hi
        obtain ⟨s'', hs'', _, hr''⟩ := hp1 i (by omega)
        rw [hie, hs1] at hs''
        cases hs''
        obtain ⟨_, _, _, _, _, _, hal'', _⟩ := recvPacket_facts hr''
        rwa [List.getD_eq_getElem?_getD, hx] at hal''
      have hlenT : ∀ u, cipherBlk s.cipher ∣ u.length →
          (((s.cipherOf toyPrims).encrypt (F ++ u)).drop F.length).length = u.length := by
        intro u hu
        rw [List.length_drop, hC.len _ (by rw [List.length_append]; exact Nat.dvd_add hFal hu)]
        simp
      set L' := min u1.length u2.length with hL'
      have hL'al : cipherBlk s.cipher ∣ L' := by
        rcases le_total u1.length u2.length with h | h
        · rw [hL', Nat.min_eq_left h]; exact hal1
        · rw [hL', Nat.min_eq_right h]; exact hal2
      have hT : (((s.cipherOf toyPrims).encrypt (F ++ u1)).drop F.length).take L' =
          (((s.cipherOf toyPrims).encrypt (F ++ u2)).drop F.length).take L' := by
        have e1 := take_of_prefix hq1 (L := L') (by
          rw [List.length_append, hlenT u1 hal1]; omega)
        have e2 := take_of_prefix hq2 (L := L') (by
          rw [List.length_append, hlenT u2 hal2]; omega)
        rw [List.take_append_of_le_length (by rw [hlenT u1 hal1]; omega)] at e1
        rw [List.take_append_of_le_length (by rw [hlenT u2 hal2]; omega)] at e2
        rw [e1, e2]
      have hencTake : ∀ u, cipherBlk s.cipher ∣ u.length → L' ≤ u.length →
          (s.cipherOf toyPrims).encrypt (F ++ u.take L') =
            (s.cipherOf toyPrims).encrypt F ++
              (((s.cipherOf toyPrims).encrypt (F ++ u)).drop F.length).take L' := by
        intro u hu hle
        have hal' : cipherBlk s.cipher ∣ (F ++ u.take L').length := by
          rw [List.length_append, List.length_take, Nat.min_eq_left hle]
          exact Nat.dvd_add hFal hL'al
        have hpre := hC.pre (F ++ u.take L') (u.drop L') hal'
        rw [List.append_assoc, List.take_append_drop] at hpre
        have hl := hC.len _ hal'
        rw [prefix_eq_take_of_length hpre hl, List.length_append, List.length_take,
          Nat.min_eq_left hle]
        conv_lhs => rw [enc_split hC hFal (Y := u)]
        rw [← hC.len _ hFal, List.take_length_add_append, hC.len _ hFal]
      have huL : u1.take L' = u2.take L' := by
        have hx := hencTake u1 hal1 (by omega)
        have hy := hencTake u2 hal2 (by omega)
        rw [hT, ← hy] at hx
        have := hC.inj _ _ (by
          rw [List.length_append, List.length_take, Nat.min_eq_left (by omega)]
          exact Nat.dvd_add hFal hL'al) (by simp; omega) hx
        exact List.append_cancel_left this
      -- The packet header.
      have hhead : ∀ (c pad : Bytes), (unencryptedPacket c pad).take 4 =
          beNat 4 (1 + c.length + pad.length) := by
        intro c pad
        simp only [unencryptedPacket, List.append_assoc]
        rw [List.take_append_of_le_length (by simp)]
        exact List.take_of_length_le (by simp)
      have hbyte : ∀ (c pad : Bytes), (unencryptedPacket c pad).drop 4 =
          UInt8.ofNat pad.length :: (c ++ pad) := by
        intro c pad
        simp only [unencryptedPacket, List.append_assoc]
        rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp)]
        rfl
      have hh : beNat 4 (1 + (c1.getD k []).length + pad1.length) =
          beNat 4 (1 + (c2.getD k []).length + pad2.length) := by
        rw [← hhead, ← hhead, ← hu1, ← hu2]
        have e1 : u1.take 4 = (u1.take L').take 4 := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have e2 : u2.take 4 = (u2.take L').take 4 := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [e1, e2, huL]
      have hpl := beNat_inj (by omega) (by omega) hh
      have hueq : u1 = u2 := by
        have hl12 : u1.length = u2.length := by omega
        rw [← List.take_length (l := u1), ← List.take_length (l := u2), ← hl12]
        have : L' = u1.length := by rw [hL']; omega
        rw [← this, huL]
      have hdrop : UInt8.ofNat pad1.length :: (c1.getD k [] ++ pad1) =
          UInt8.ofNat pad2.length :: (c2.getD k [] ++ pad2) := by
        have e := hueq
        rw [hu1, hu2] at e
        have := congrArg (List.drop 4) e
        rwa [hbyte, hbyte] at this
      have hpadeq : pad1.length = pad2.length := by
        have h := congrArg UInt8.toNat (List.cons.inj hdrop).1
        simp only [UInt8.toNat_ofNat'] at h
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      have hceq : c1.getD k [] = c2.getD k [] :=
        (List.append_inj (List.cons.inj hdrop).2 (by omega)).1
      have hmeq : m1 = m2 := by rw [hm1, hm2, hueq, hseq]
      have hpeq : p1.getD k [] = p2.getD k [] := by
        rw [hceq] at hz1
        exact compress_inj hz1 hz2
      refine ⟨?_, ?_, ?_⟩
      · rw [take_succ_getD p1 hk1, take_succ_getD p2 hk2, hp, hpeq]
      · rw [take_succ_getD U1 (by omega), take_succ_getD U2 (by omega), hu]
        exact congrArg (fun x => U2.take k ++ [x]) hueq
      · rw [take_succ_getD M1 (by omega), take_succ_getD M2 (by omega), hm]
        exact congrArg (fun x => M2.take k ++ [x]) hmeq
  rcases le_total p1.length p2.length with h | h
  · left
    have := (claim p1.length (by omega)).1
    rw [List.take_length] at this
    rw [this]; exact List.take_prefix _ _
  · right
    have := (claim p2.length (by omega)).1
    rw [List.take_length] at this
    rw [← this]; exact List.take_prefix _ _

/-! ## The longest parse -/

theorem dw_nil (strict : Strict) (dir : Dir) (K : List KexOutput) (L : Limits) (ig : List Nat) :
    DirectionWire RecvPacketForm toyPrims dir K L [] [] ig true strict := by
  refine ⟨[], [], [], rfl, rfl, rfl, fun i hi => absurd hi (by simp), ?_⟩
  simp [epochIdxExcept, epochAt, pick, wireOf, interleave]

theorem sound_nil (strict : Strict) (dir : Dir) (K : List KexOutput) (L : Limits) (ig : List Nat)
    (wire : Bytes) : RecvDirectionSound toyPrims dir K L wire [] ig strict :=
  ⟨[], wire, rfl, dw_nil strict dir K L ig⟩

theorem dw_length {dir : Dir} {K : List KexOutput} {L : Limits} {ig : List Nat} {pay : List Bytes}
    {w : Bytes} (h : DirectionWire RecvPacketForm toyPrims dir K L pay w ig true strict) :
    pay.length ≤ w.length := by
  obtain ⟨c, U, M, _, hU, hM, hp, rfl⟩ := dw_packets (fun _ _ _ _ _ _ h => h) h
  rw [dw_pieces (L := L) hU hM (fun i hi => by
    obtain ⟨s, hs, _, hr⟩ := hp i hi; exact ⟨s, hs, _, _, hr⟩)]
  apply length_flatten_range_ge
  intro i hi
  obtain ⟨s, hs, _, hr⟩ := hp i hi
  obtain ⟨_, _, _, _, _, h8, hal, _⟩ := recvPacket_facts hr
  have hC := epoch_streamFacts s (epochAt_iv hs)
  simp only [piece, hs, List.length_append, List.length_drop]
  have hFal : cipherBlk s.cipher ∣ (pick U (priorIdx ig pay i)).flatten.length := by
    apply dvd_flatten_length
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_pick hx
    obtain ⟨hji, hje⟩ := mem_priorIdx.mp hj
    obtain ⟨s', hs', _, hr'⟩ := hp j (by omega)
    rw [hje, hs] at hs'
    cases hs'
    obtain ⟨_, _, _, _, _, _, hal', _⟩ := recvPacket_facts hr'
    rwa [List.getD_eq_getElem?_getD, hx] at hal'
  rw [hC.len _ (by rw [List.length_append]; exact Nat.dvd_add hFal hal)]
  simp only [List.length_append]
  omega

theorem sound_length {dir : Dir} {K : List KexOutput} {L : Limits} {ig : List Nat} {wire : Bytes}
    {d : List Bytes} (h : RecvDirectionSound toyPrims dir K L wire d ig strict) :
    d.length ≤ wire.length := by
  obtain ⟨used, rest, rfl, hd⟩ := h
  have := dw_length hd
  simp only [List.length_append]
  omega

open Classical in
theorem exists_longest (strict : Strict) (dir : Dir) (K : List KexOutput) (L : Limits)
    (ig : List Nat) (wire : Bytes) :
    ∃ d, RecvDirectionSound toyPrims dir K L wire d ig strict ∧
      ∀ d', RecvDirectionSound toyPrims dir K L wire d' ig strict → d'.length ≤ d.length := by
  let Q : Nat → Prop := fun k =>
    ∃ d, RecvDirectionSound toyPrims dir K L wire d ig strict ∧ d.length = k
  have hQ0 : Q 0 := ⟨[], sound_nil strict dir K L ig wire, rfl⟩
  obtain ⟨d, hd, hdl⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le wire.length) hQ0
  refine ⟨d, hd, fun d' hd' => ?_⟩
  rw [hdl]
  exact Nat.le_findGreatest (sound_length hd') ⟨d', hd', rfl⟩

/-- The longest list of payloads some prefix of the bytes carries. -/
noncomputable def parse (strict : Strict) (dir : Dir) (K : List KexOutput) (L : Limits)
    (ig : List Nat) (wire : Bytes) : List Bytes :=
  Classical.choose (exists_longest strict dir K L ig wire)

theorem parse_sound (strict : Strict) (dir : Dir) (K : List KexOutput) (L : Limits) (ig : List Nat)
    (wire : Bytes) :
    RecvDirectionSound toyPrims dir K L wire (parse strict dir K L ig wire) ig strict :=
  (Classical.choose_spec (exists_longest strict dir K L ig wire)).1

/-- Every list some prefix carries is a prefix of the parse. -/
theorem parse_greatest {dir : Dir} {K : List KexOutput} {L : Limits} {ig : List Nat} {wire : Bytes}
    {d : List Bytes} (h : RecvDirectionSound toyPrims dir K L wire d ig strict) :
    d <+: parse strict dir K L ig wire := by
  have hmax := (Classical.choose_spec (exists_longest strict dir K L ig wire)).2 d h
  obtain ⟨u1, r1, e1, h1⟩ := h
  obtain ⟨u2, r2, e2, h2⟩ := parse_sound strict dir K L ig wire
  rcases recv_comparable h1 h2 ⟨r1, e1.symm⟩ ⟨r2, e2.symm⟩ with hp | hp
  · exact hp
  · have := List.IsPrefix.eq_of_length hp (le_antisymm hp.length_le hmax)
    rw [this]

/-! ## Key epochs from the receive materials -/

theorem epochAt_eq_of_materials {d : Dir} {mats : List Material} {K K' : List KexOutput}
    (h : Interface.MaterialsAt toyPrims d mats K) (h' : Interface.MaterialsAt toyPrims d mats K') :
    epochAt toyPrims d K = epochAt toyPrims d K' := by
  funext e
  cases e with
  | zero => rfl
  | succ e =>
    cases hm : mats[e]? with
    | some m => rw [← h.2 e m hm, ← h'.2 e m hm]
    | none =>
      have hle : mats.length ≤ e := List.getElem?_eq_none_iff.mp hm
      have hK : K[e]? = none := List.getElem?_eq_none_iff.mpr (by rw [← h.1]; exact hle)
      have hK' : K'[e]? = none := List.getElem?_eq_none_iff.mpr (by rw [← h'.1]; exact hle)
      simp [epochAt, hK, hK']

theorem dw_congr {R : PacketRule} {dir : Dir} {K K' : List KexOutput}
    (h : epochAt toyPrims dir K = epochAt toyPrims dir K') {L : Limits} {pay : List Bytes} {w : Bytes}
    {ig : List Nat} {ae : Bool} :
    DirectionWire R toyPrims dir K L pay w ig ae strict ↔
      DirectionWire R toyPrims dir K' L pay w ig ae strict := by
  unfold DirectionWire
  rw [h]

theorem sound_congr {dir : Dir} {K K' : List KexOutput} (h : epochAt toyPrims dir K = epochAt toyPrims dir K')
    {L : Limits} {wire : Bytes} {d : List Bytes} {ig : List Nat} :
    RecvDirectionSound toyPrims dir K L wire d ig strict ↔
      RecvDirectionSound toyPrims dir K' L wire d ig strict := by
  unfold RecvDirectionSound
  simp only [dw_congr h]

/-- RFC 4253 section 6.1: the example's receive limits, the minimum. -/
def ownLimits : Limits := defaultPeerLimits

open Classical in
/-- The example's reader: the longest parse under the key epochs of the
receive materials. -/
noncomputable def payloads (strict : Strict) (mats : List Material) (ig : List Nat) (wire : Bytes) :
    List Bytes :=
  if h : ∃ K, Interface.MaterialsAt toyPrims .c2s mats K then
    parse strict .c2s (Classical.choose h) ownLimits ig wire
  else []

theorem readSound (strict : Strict) (mats : List Material) (kexes : List KexOutput) (ig : List Nat)
    (wire : Bytes) (h : Interface.MaterialsAt toyPrims .c2s mats kexes) :
    RecvDirectionSound toyPrims .c2s kexes ownLimits wire (payloads strict mats ig wire) ig
      strict := by
  have hex : ∃ K, Interface.MaterialsAt toyPrims .c2s mats K := ⟨kexes, h⟩
  unfold payloads
  rw [dite_eq_left hex]
  exact (sound_congr (epochAt_eq_of_materials (Classical.choose_spec hex) h)).mp
    (parse_sound _ _ _ _ _ _)

theorem readComplete (strict : Strict) (mats : List Material) (kexes : List KexOutput)
    (ig : List Nat) (wire : Bytes) (h : Interface.MaterialsAt toyPrims .c2s mats kexes) :
    RecvDirectionComplete toyPrims .c2s kexes ownLimits wire (payloads strict mats ig wire) ig
      strict := by
  intro pay used rest hw hd
  have hex : ∃ K, Interface.MaterialsAt toyPrims .c2s mats K := ⟨kexes, h⟩
  unfold payloads
  rw [dite_eq_left hex]
  apply parse_greatest
  refine (sound_congr (epochAt_eq_of_materials h (Classical.choose_spec hex))).mp ?_
  exact ⟨used, rest, hw, directionWire_send_recv hd⟩

theorem readPrefix (strict : Strict) (mats : List Material) (ig : List Nat) (wire more : Bytes) :
    payloads strict mats ig wire <+: payloads strict mats ig (wire ++ more) := by
  unfold payloads
  split
  · rename_i hex
    apply parse_greatest
    obtain ⟨used, rest, hw, hd⟩ := parse_sound strict .c2s (Classical.choose hex) ownLimits ig wire

    exact ⟨used, rest ++ more, by rw [hw, List.append_assoc], hd⟩
  · exact List.prefix_refl _

end SshSpec.Satisfiable
