import TlsProtoSpec

/-!
# TLS wire format: one meaning per byte string

Properties of the presentation-language grammars of `TlsProtoSpec`
(RFC 8446 3, 4, 5, 6), proved from their own definitions.

`Grammar.Parses g b v` is `g.syn v ∧ g.enc v = b`: by definition the
decoder accepts exactly the encodings of values within the RFC's ranges,
and encoding a value then decoding gives the value back whenever the
decoding is unique. This file proves the uniqueness:

* `PrefixFree g`: an encoding is never a proper prefix of another
  encoding (the length-prefixed vectors of 3.4, the fixed-width numbers of
  3.3, and every struct built from them).
* `Unambiguous g`: a byte string has at most one meaning. The messages
  whose last field runs to the end of their framing (ClientHello and
  ServerHello with their optional extensions, Finished) are unambiguous;
  the rest are prefix-free.
* `bodyParses_unique`: a handshake message body of a given type has one
  meaning (4).
* `streamSplits_unique`: a handshake byte stream splits into messages and
  a pending tail in exactly one way (5.1).
* `tlsPlaintextG_prefixFree`, `tlsCiphertextG_prefixFree`,
  `alertG_prefixFree`: records and alerts (5.1, 5.2, 6).
-/

namespace Tls
namespace Wire

/-- No encoding is a proper prefix of another. -/
def PrefixFree {α : Type} (g : Grammar α) : Prop :=
  ∀ v w x y, g.syn v → g.syn w → g.enc v ++ x = g.enc w ++ y → v = w ∧ x = y

/-- A byte string has at most one meaning. -/
def Unambiguous {α : Type} (g : Grammar α) : Prop :=
  ∀ b v w, g.Parses b v → g.Parses b w → v = w

theorem PrefixFree.unambiguous {α : Type} {g : Grammar α} (h : PrefixFree g) : Unambiguous g := by
  intro b v w hv hw
  exact (h v w [] [] hv.1 hw.1 (by rw [List.append_nil, List.append_nil, hv.2, hw.2])).1

/-! ## Fixed-width numbers (3.3) -/

theorem be_length (w n : Nat) : (be w n).length = w := by simp [be]

theorem foldl256_acc (l : Bytes) (acc : Nat) :
    l.foldl (fun a x => a * 256 + x.toNat) acc = acc * 256 ^ l.length + beNat l := by
  induction l generalizing acc with
  | nil => simp [beNat]
  | cons d l ih =>
    simp only [List.foldl_cons, List.length_cons, beNat]
    rw [ih, ih (0 * 256 + _), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm 256]

theorem beNat_be : ∀ w n, beNat (be w n) = n % 256 ^ w := by
  intro w
  induction w with
  | zero => intro n; simp [be, beNat, Nat.mod_one]
  | succ w ih =>
    intro n
    have hbe : be (w + 1) n = UInt8.ofNat (n / 256 ^ w % 256) :: be w n := by
      simp [be, List.range_succ]
    rw [hbe]
    simp only [beNat, List.foldl_cons]
    rw [foldl256_acc, be_length, ih n]
    have hx : (UInt8.ofNat (n / 256 ^ w % 256)).toNat = n / 256 ^ w % 256 := by simp
    have h0 : 0 * 256 + n / 256 ^ w % 256 = n / 256 ^ w % 256 := by omega
    rw [hx, h0, Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (256 ^ w)]
    exact Nat.add_comm _ _

theorem be_injective {w a b : Nat} (ha : a < 256 ^ w) (hb : b < 256 ^ w) (h : be w a = be w b) : a = b := by
  have := congrArg beNat h
  rwa [beNat_be, beNat_be, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem u16_length (x : UInt16) : (u16 x).length = 2 := be_length _ _
theorem u32_length (x : UInt32) : (u32 x).length = 4 := be_length _ _

theorem u16_injective {a b : UInt16} (h : u16 a = u16 b) : a = b := by
  have := be_injective (w := 2) (UInt16.toNat_lt a) (UInt16.toNat_lt b) h
  exact UInt16.toNat_inj.mp this

theorem u32_injective {a b : UInt32} (h : u32 a = u32 b) : a = b := by
  have := be_injective (w := 4) (UInt32.toNat_lt a) (UInt32.toNat_lt b) h
  exact UInt32.toNat_inj.mp this

theorem fixed_prefix {a b x y : Bytes} (hl : a.length = b.length) (e : a ++ x = b ++ y) : a = b ∧ x = y :=
  List.append_inj e hl

theorem u16_prefix {a b : UInt16} {x y : Bytes} (e : u16 a ++ x = u16 b ++ y) : a = b ∧ x = y := by
  obtain ⟨h1, h2⟩ := fixed_prefix (by rw [u16_length, u16_length]) e
  exact ⟨u16_injective h1, h2⟩

theorem u32_prefix {a b : UInt32} {x y : Bytes} (e : u32 a ++ x = u32 b ++ y) : a = b ∧ x = y := by
  obtain ⟨h1, h2⟩ := fixed_prefix (by rw [u32_length, u32_length]) e
  exact ⟨u32_injective h1, h2⟩

theorem u8_prefix {a b : UInt8} {x y : Bytes} (e : u8 a ++ x = u8 b ++ y) : a = b ∧ x = y := by
  simpa [u8] using e

theorem u16s_injective : ∀ {l l' : List UInt16}, l.flatMap u16 = l'.flatMap u16 → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [u16, be] at h
  | _ :: _, [], h => by simp [u16, be] at h
  | a :: l, b :: l', h => by
    simp only [List.flatMap_cons] at h
    replace h := u16_prefix h
    obtain ⟨rfl, h⟩ := h
    rw [u16s_injective h]

/-! ## Variable-length vectors (3.4) -/

theorem lenWidth_fits {r : Bound} (hc : r.ceiling < 2 ^ 32) {n : Nat} (hn : n ≤ r.ceiling) :
    n < 256 ^ lenWidth r.ceiling := by
  unfold lenWidth
  split
  · omega
  · split
    · have : (256 : Nat) ^ 2 = 2 ^ 16 := by decide
      omega
    · split
      · have : (256 : Nat) ^ 3 = 2 ^ 24 := by decide
        omega
      · have : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
        omega

theorem vec_prefix {r : Bound} (hc : r.ceiling < 2 ^ 32) {a b x y : Bytes} (ha : r.Holds a) (hb : r.Holds b)
    (e : vec r a ++ x = vec r b ++ y) : a = b ∧ x = y := by
  simp only [vec, List.append_assoc] at e
  replace e := fixed_prefix (by rw [be_length, be_length]) e
  obtain ⟨hl, e⟩ := e
  have hlen := be_injective (lenWidth_fits hc ha.2) (lenWidth_fits hc hb.2) hl
  have := fixed_prefix hlen e
  exact this

/-- The concrete bounds of this spec are below 2^32. -/
macro "bound_ok" : tactic => `(tactic| decide)

theorem opaqueVec_prefixFree (r : Bound) (hc : r.ceiling < 2 ^ 32) : PrefixFree (opaqueVec r) :=
  fun _ _ _ _ hv hw e => vec_prefix hc hv hw e

theorem u8Vec_prefixFree (r : Bound) (hc : r.ceiling < 2 ^ 32) : PrefixFree (u8Vec r) :=
  fun _ _ _ _ hv hw e => vec_prefix hc hv hw e

theorem u16Vec_prefixFree (r : Bound) (hc : r.ceiling < 2 ^ 32) : PrefixFree (u16Vec r) := by
  intro v w x y hv hw e
  obtain ⟨h1, h2⟩ := vec_prefix hc hv hw e
  exact ⟨u16s_injective h1, h2⟩

theorem flatMap_prefixFree {α : Type} {g : Grammar α} (hg : PrefixFree g) :
    ∀ {l l' : List α}, (∀ v ∈ l, g.syn v) → (∀ v ∈ l', g.syn v) →
      l.flatMap g.enc = l'.flatMap g.enc → (∀ v, g.syn v → g.enc v ≠ []) → l = l'
  | [], [], _, _, _, _ => rfl
  | [], v :: _, _, h', e, hne => by
    simp only [List.flatMap_nil, List.flatMap_cons] at e
    exact absurd (List.append_eq_nil_iff.mp e.symm).1 (hne v (h' v (by simp)))
  | v :: _, [], h, _, e, hne => by
    simp only [List.flatMap_nil, List.flatMap_cons] at e
    exact absurd (List.append_eq_nil_iff.mp e).1 (hne v (h v (by simp)))
  | v :: l, w :: l', h, h', e, hne => by
    simp only [List.flatMap_cons] at e
    replace e := hg v w _ _ (h v (by simp)) (h' w (by simp)) e
    obtain ⟨rfl, e⟩ := e
    rw [flatMap_prefixFree hg (fun u hu => h u (by simp [hu])) (fun u hu => h' u (by simp [hu])) e hne]

theorem listVec_prefixFree {α : Type} (r : Bound) (hc : r.ceiling < 2 ^ 32) {g : Grammar α}
    (hg : PrefixFree g) (hne : ∀ v, g.syn v → g.enc v ≠ []) : PrefixFree (listVec r g) := by
  intro v w x y hv hw e
  obtain ⟨h1, h2⟩ := vec_prefix hc hv.2 hw.2 e
  exact ⟨flatMap_prefixFree hg hv.1 hw.1 h1 hne, h2⟩

theorem u16G_prefixFree : PrefixFree u16G := fun _ _ _ _ _ _ e => u16_prefix e
theorem u32G_prefixFree : PrefixFree u32G := fun _ _ _ _ _ _ e => u32_prefix e
theorem emptyG_prefixFree : PrefixFree emptyG := fun _ _ _ _ _ _ e => ⟨rfl, by simpa [emptyG] using e⟩
theorem anyG_unambiguous : Unambiguous anyG := fun _ _ _ hv hw => hv.2.trans hw.2.symm

/-! ## Extensions (4.2) -/

theorem extensionG_prefixFree : PrefixFree extensionG := by
  intro v w x y hv hw e
  obtain ⟨t, d⟩ := v
  obtain ⟨t', d'⟩ := w
  simp only [extensionG, List.append_assoc] at e hv hw
  replace e := u16_prefix e
  obtain ⟨rfl, e⟩ := e
  obtain ⟨rfl, rfl⟩ := vec_prefix (by bound_ok) hv hw e
  exact ⟨rfl, rfl⟩

theorem extensionG_ne_nil (v : Extension) : extensionG.enc v ≠ [] := by
  simp [extensionG, u16, be]

theorem extsG_prefixFree (r : Bound) (hc : r.ceiling < 2 ^ 32) : PrefixFree (extsG r) :=
  listVec_prefixFree r hc extensionG_prefixFree (fun v _ => extensionG_ne_nil v)

theorem extsG_ne_nil (r : Bound) (es : List Extension) : (extsG r).enc es ≠ [] := by
  simp only [extsG, listVec, vec]
  intro h
  have := congrArg List.length h
  simp only [List.length_append, be_length, List.length_nil] at this
  unfold lenWidth at this
  split at this <;> (try split at this) <;> (try split at this) <;> omega

/-! ## Handshake messages (4) -/

theorem clientHelloG_unambiguous : Unambiguous clientHelloG := by
  intro b v w hv hw
  obtain ⟨⟨hr, hs, hc, hm, he⟩, ev⟩ := hv
  obtain ⟨⟨hr', hs', hc', hm', he'⟩, ew⟩ := hw
  have e := ev.trans ew.symm
  obtain ⟨lv, rnd, sid, cs, cm, ex⟩ := v
  obtain ⟨lv', rnd', sid', cs', cm', ex'⟩ := w
  simp only at hr hs hc hm he hr' hs' hc' hm' he'
  simp only [clientHelloG, List.append_assoc] at e
  replace e := u16_prefix e
  obtain ⟨rfl, e⟩ := e
  replace e := fixed_prefix (by rw [hr, hr']) e
  obtain ⟨rfl, e⟩ := e
  replace e := vec_prefix (by bound_ok) hs hs' e
  obtain ⟨rfl, e⟩ := e
  replace e := vec_prefix (by bound_ok) hc hc' e
  obtain ⟨hcs, e⟩ := e
  replace e := vec_prefix (by bound_ok) hm hm' e
  obtain ⟨rfl, e⟩ := e
  have hex : ex = ex' := by
    cases ex <;> cases ex'
    · rfl
    · exact absurd e.symm (extsG_ne_nil _ _)
    · exact absurd e (extsG_ne_nil _ _)
    · rw [(extsG_prefixFree _ (by bound_ok) _ _ [] [] he he' (by simpa using e)).1]
  rw [u16s_injective hcs, hex]

theorem serverHelloG_unambiguous : Unambiguous serverHelloG := by
  intro b v w hv hw
  obtain ⟨⟨hr, hs, he⟩, ev⟩ := hv
  obtain ⟨⟨hr', hs', he'⟩, ew⟩ := hw
  have e := ev.trans ew.symm
  obtain ⟨lv, rnd, sid, cs, cm, ex⟩ := v
  obtain ⟨lv', rnd', sid', cs', cm', ex'⟩ := w
  simp only at hr hs he hr' hs' he'
  simp only [serverHelloG, List.append_assoc] at e
  replace e := u16_prefix e
  obtain ⟨rfl, e⟩ := e
  replace e := fixed_prefix (by rw [hr, hr']) e
  obtain ⟨rfl, e⟩ := e
  replace e := vec_prefix (by bound_ok) hs hs' e
  obtain ⟨rfl, e⟩ := e
  replace e := u16_prefix e
  obtain ⟨rfl, e⟩ := e
  replace e := u8_prefix e
  obtain ⟨rfl, e⟩ := e
  have hex : ex = ex' := by
    cases ex <;> cases ex'
    · rfl
    · exact absurd e.symm (extsG_ne_nil _ _)
    · exact absurd e (extsG_ne_nil _ _)
    · rw [(extsG_prefixFree _ (by bound_ok) _ _ [] [] he he' (by simpa using e)).1]
  rw [hex]

theorem encryptedExtensionsG_prefixFree : PrefixFree encryptedExtensionsG :=
  extsG_prefixFree _ (by bound_ok)

theorem certificateRequestG_prefixFree : PrefixFree certificateRequestG := by
  intro v w x y hv hw e
  obtain ⟨c, es⟩ := v
  obtain ⟨c', es'⟩ := w
  simp only [certificateRequestG, List.append_assoc] at e hv hw
  replace e := vec_prefix (by bound_ok) hv.1 hw.1 e
  obtain ⟨rfl, e⟩ := e
  obtain ⟨rfl, rfl⟩ := extsG_prefixFree _ (by bound_ok) _ _ _ _ hv.2 hw.2 e
  exact ⟨rfl, rfl⟩

theorem certificateEntryG_prefixFree : PrefixFree certificateEntryG := by
  intro v w x y hv hw e
  obtain ⟨c, es⟩ := v
  obtain ⟨c', es'⟩ := w
  simp only [certificateEntryG, List.append_assoc] at e hv hw
  replace e := vec_prefix (by bound_ok) hv.1 hw.1 e
  obtain ⟨rfl, e⟩ := e
  obtain ⟨rfl, rfl⟩ := extsG_prefixFree _ (by bound_ok) _ _ _ _ hv.2 hw.2 e
  exact ⟨rfl, rfl⟩

theorem certificateEntryG_ne_nil (v : CertificateEntry) : certificateEntryG.enc v ≠ [] := by
  simp only [certificateEntryG, vec]
  intro h
  have := congrArg List.length h
  simp [be_length, lenWidth] at this

theorem certificateG_prefixFree : PrefixFree certificateG := by
  intro v w x y hv hw e
  obtain ⟨c, l⟩ := v
  obtain ⟨c', l'⟩ := w
  simp only [certificateG, List.append_assoc] at e hv hw
  replace e := vec_prefix (by bound_ok) hv.1 hw.1 e
  obtain ⟨rfl, e⟩ := e
  obtain ⟨rfl, rfl⟩ := listVec_prefixFree _ (by bound_ok) certificateEntryG_prefixFree
    (fun v _ => certificateEntryG_ne_nil v) _ _ _ _ hv.2 hw.2 e
  exact ⟨rfl, rfl⟩

theorem certificateVerifyG_prefixFree : PrefixFree certificateVerifyG := by
  intro v w x y hv hw e
  obtain ⟨a, s⟩ := v
  obtain ⟨a', s'⟩ := w
  simp only [certificateVerifyG, List.append_assoc] at e hv hw
  replace e := u16_prefix e
  obtain ⟨rfl, e⟩ := e
  obtain ⟨rfl, rfl⟩ := vec_prefix (by bound_ok) hv hw e
  exact ⟨rfl, rfl⟩

theorem finishedG_prefixFree (h : HashAlg) : PrefixFree (finishedG h) := by
  intro v w x y hv hw e
  simp only [finishedG] at e hv hw
  exact fixed_prefix (by rw [hv, hw]) e

theorem newSessionTicketG_prefixFree : PrefixFree newSessionTicketG := by
  intro v w x y hv hw e
  obtain ⟨l, a, n, t, es⟩ := v
  obtain ⟨l', a', n', t', es'⟩ := w
  simp only [newSessionTicketG, List.append_assoc] at e hv hw
  replace e := u32_prefix e
  obtain ⟨rfl, e⟩ := e
  replace e := u32_prefix e
  obtain ⟨rfl, e⟩ := e
  replace e := vec_prefix (by bound_ok) hv.1 hw.1 e
  obtain ⟨rfl, e⟩ := e
  replace e := vec_prefix (by bound_ok) hv.2.1 hw.2.1 e
  obtain ⟨rfl, e⟩ := e
  obtain ⟨rfl, rfl⟩ := extsG_prefixFree _ (by bound_ok) _ _ _ _ hv.2.2 hw.2.2 e
  exact ⟨rfl, rfl⟩

theorem keyUpdateG_prefixFree : PrefixFree keyUpdateG := fun _ _ _ _ _ _ e => u8_prefix e

/-- RFC 8446 4: a handshake body of a given type has one meaning. -/
theorem bodyParses_unique {h : HashAlg} {t : UInt8} {bytes : Bytes} {b b' : Body}
    (hb : BodyParses h t bytes b) (hb' : BodyParses h t bytes b') : b = b' := by
  obtain ⟨ht, hs, he⟩ := hb
  obtain ⟨ht', hs', he'⟩ := hb'
  have e := he.trans he'.symm
  have htt := ht.trans ht'.symm
  cases b <;> cases b' <;> simp only [Body.msgType] at htt <;>
    try (exact absurd htt (by decide))
  all_goals simp only [Body.enc, Body.syn] at e hs hs' ⊢
  · rw [clientHelloG_unambiguous _ _ _ ⟨hs, rfl⟩ ⟨hs', e.symm⟩]
  · rw [serverHelloG_unambiguous _ _ _ ⟨hs, rfl⟩ ⟨hs', e.symm⟩]
  · rw [(encryptedExtensionsG_prefixFree.unambiguous) _ _ _ ⟨hs, rfl⟩ ⟨hs', e.symm⟩]
  · rw [(certificateRequestG_prefixFree.unambiguous) _ _ _ ⟨hs, rfl⟩ ⟨hs', e.symm⟩]
  · rw [(certificateG_prefixFree.unambiguous) _ _ _ ⟨hs, rfl⟩ ⟨hs', e.symm⟩]
  · rw [(certificateVerifyG_prefixFree.unambiguous) _ _ _ ⟨hs, rfl⟩ ⟨hs', e.symm⟩]
  · rw [e]
  · rw [(newSessionTicketG_prefixFree.unambiguous) _ _ _ ⟨hs, rfl⟩ ⟨hs', e.symm⟩]
  · simpa [keyUpdateG, u8] using e

/-! ## Handshake framing and records (4, 5.1, 5.2, 6) -/

theorem handshakeG_prefixFree : PrefixFree handshakeG := by
  intro v w x y hv hw e
  obtain ⟨t, b⟩ := v
  obtain ⟨t', b'⟩ := w
  simp only [handshakeG, List.append_assoc] at e hv hw
  replace e := u8_prefix e
  obtain ⟨rfl, e⟩ := e
  replace e := fixed_prefix (by rw [be_length, be_length]) e
  obtain ⟨hl, e⟩ := e
  have h3 : (256 : Nat) ^ 3 = 2 ^ 24 := by decide
  have hlen := be_injective (by rw [h3]; exact hv) (by rw [h3]; exact hw) hl
  obtain ⟨rfl, rfl⟩ := fixed_prefix hlen e
  exact ⟨rfl, rfl⟩

theorem handshakeG_ne_nil (m : Handshake) : handshakeG.enc m ≠ [] := by
  simp [handshakeG, u8]

/-- RFC 8446 5.1: a handshake byte stream splits into whole messages and a
pending tail that starts no whole message in exactly one way. -/
theorem streamSplits_unique {stream pending pending' : Bytes} {msgs msgs' : List Handshake}
    (h : StreamSplits stream msgs pending) (h' : StreamSplits stream msgs' pending') :
    msgs = msgs' ∧ pending = pending' := by
  obtain ⟨hs, he, hp⟩ := h
  obtain ⟨hs', he', hp'⟩ := h'
  rw [he] at he'
  clear he
  induction msgs generalizing msgs' with
  | nil =>
    cases msgs' with
    | nil => exact ⟨rfl, by simpa using he'⟩
    | cons m ms =>
      simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc] at he'
      exact absurd ⟨m, _, hs' m (by simp), he'⟩ hp
  | cons m ms ih =>
    cases msgs' with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc] at he'
      exact absurd ⟨m, _, hs m (by simp), he'.symm⟩ hp'
    | cons m' ms' =>
      simp only [List.flatMap_cons, List.append_assoc] at he'
      replace he' := handshakeG_prefixFree m m' _ _ (hs m (by simp)) (hs' m' (by simp)) he'
      obtain ⟨rfl, he'⟩ := he'
      obtain ⟨rfl, rfl⟩ := ih (fun u hu => hs u (by simp [hu])) (fun u hu => hs' u (by simp [hu])) he'
      exact ⟨rfl, rfl⟩

theorem tlsPlaintextG_prefixFree : PrefixFree tlsPlaintextG := by
  intro v w x y hv hw e
  obtain ⟨c, l, f⟩ := v
  obtain ⟨c', l', f'⟩ := w
  simp only [tlsPlaintextG, List.append_assoc] at e hv hw
  replace e := u8_prefix e
  obtain ⟨rfl, e⟩ := e
  replace e := u16_prefix e
  obtain ⟨rfl, e⟩ := e
  replace e := fixed_prefix (by rw [be_length, be_length]) e
  obtain ⟨hl, e⟩ := e
  have h2 : (256 : Nat) ^ 2 = 2 ^ 16 := by decide
  have hlen := be_injective (by rw [h2]; exact hv) (by rw [h2]; exact hw) hl
  obtain ⟨rfl, rfl⟩ := fixed_prefix hlen e
  exact ⟨rfl, rfl⟩

theorem tlsCiphertextG_prefixFree : PrefixFree tlsCiphertextG := by
  intro v w x y hv hw e
  obtain ⟨c, l, f⟩ := v
  obtain ⟨c', l', f'⟩ := w
  simp only [tlsCiphertextG, List.append_assoc] at e hv hw
  replace e := u8_prefix e
  obtain ⟨rfl, e⟩ := e
  replace e := u16_prefix e
  obtain ⟨rfl, e⟩ := e
  replace e := fixed_prefix (by rw [be_length, be_length]) e
  obtain ⟨hl, e⟩ := e
  have h2 : (256 : Nat) ^ 2 = 2 ^ 16 := by decide
  have hlen := be_injective (by rw [h2]; exact hv) (by rw [h2]; exact hw) hl
  obtain ⟨rfl, rfl⟩ := fixed_prefix hlen e
  exact ⟨rfl, rfl⟩

theorem alertG_prefixFree : PrefixFree alertG := by
  intro v w x y _ _ e
  obtain ⟨l, d⟩ := v
  obtain ⟨l', d'⟩ := w
  simp only [alertG, List.cons_append, List.cons.injEq, List.nil_append] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨rfl, rfl⟩

end Wire
end Tls
