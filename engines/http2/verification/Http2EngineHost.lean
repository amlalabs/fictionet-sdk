import Http2EngineRoom

/-! # The canonical IPv6 host parses back to its words

RFC 3986 section 3.2.2 and RFC 4291 section 2.2: `canonicalHost` writes an
IPv6 literal as its eight 16-bit words in lowercase hexadecimal
(`hexText`), ":" between them. The key leaves the comparison: the spec
passes it to the certificate check (`ReuseAllowed`, `AuthoritiesChecked`,
RFC 9113 section 9.1.1), so it must name the same address to any reader of
IPv6 text. This file proves that it does.

- `canonicalHost_parses`: when `canonicalHost` reads the words `ws` from a
  bracketed host, it writes "[" ++ inner ++ "]" with `ipv6Words inner =
  some ws`. Every spelling of one address (compressed, expanded, with an
  embedded IPv4 address) has the same words, so the same canonical text.
- `canonicalHost_idem`: for every host, `canonicalHost` of its own output
  is that output.
- `render_parses` (the words' text read back) and `ipv6B_render` (the same
  on octets, for any eight 16-bit words) are the lemmas below them.
-/

open Http2Spec.Interface (canonicalHost hexText hexValue ipv6Words uriString ascii)
open Http2EngineOriginSpec Http2EngineSplit Http2EnginePort Http2EngineIpv6 Http2EngineRoom

namespace Http2EngineHost

/-! ## Hexadecimal digits as octets -/

theorem hexOctet_facts (d : Nat) (h : d < 16) :
    hexValue (hexOctet d) = some d ∧ hexOctet d ≠ 58 ∧ hexOctet d ≠ 46 ∧
      chr (hexOctet d) = Nat.digitChar d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨
      d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

theorem foldl_hexOctets : ∀ (ds : List Nat), (∀ d ∈ ds, d < 16) → ∀ acc,
    (ds.map hexOctet).foldl hexStep (some acc) = some (ds.foldl (fun n d => 16 * n + d) acc)
  | [], _, _ => rfl
  | d :: ds, h, acc => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have hs : hexStep (some acc) (hexOctet d) = some (16 * acc + d) := by
      simp [hexStep, (hexOctet_facts d (h d List.mem_cons_self)).1]
    rw [hs]
    exact foldl_hexOctets ds (fun x hx => h x (List.mem_cons_of_mem _ hx)) _

/-- The octets of one word's canonical text. -/
def wordText (w : Nat) : List UInt8 := ascii (hexText w)

/-- One word's text: one to four hexadecimal digits, no ":" and no ".",
read back by `hexB` as the word, and as characters `Nat.toDigits 16`. -/
theorem wordText_spec (w : Nat) (hw : w < 65536) :
    wordText w ≠ [] ∧ (58 : UInt8) ∉ wordText w ∧ (wordText w).contains 46 = false ∧
      hexB (wordText w) = some w ∧ (wordText w).map chr = Nat.toDigits 16 w := by
  obtain ⟨j, hlo, hhi⟩ := hex_place w
  have hlen := hexText_length w hw
  unfold wordText at hlen ⊢
  rw [ascii_hexFrom j w hlo hhi] at hlen ⊢
  have hd := hexFrom_lt j w
  unfold hexOctets at hlen ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro he; rw [he] at hlen; simp at hlen
  · intro hm
    obtain ⟨d, hdm, hde⟩ := List.mem_map.1 hm
    exact (hexOctet_facts d (hd d hdm)).2.1 hde
  · rw [Bool.eq_false_iff]
    intro hc
    obtain ⟨d, hdm, hde⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
    exact (hexOctet_facts d (hd d hdm)).2.2.1 hde
  · unfold hexB
    have hne : ((hexFrom j w).map hexOctet).isEmpty = false := by
      cases h : (hexFrom j w).map hexOctet with
      | nil => rw [h] at hlen; simp at hlen
      | cons _ _ => rfl
    have h4 : ¬ 4 < ((hexFrom j w).map hexOctet).length := by omega
    simp only [hne, h4, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [foldl_hexOctets _ hd 0, hexFrom_value j w hhi]
  · rw [List.map_map, toDigits_hexFrom j w hlo hhi]
    apply List.map_congr_left
    intro d hdm
    exact (hexOctet_facts d (hd d hdm)).2.2.2

/-! ## No "::" in the canonical text -/

/-- No two consecutive `a`s. -/
def NoPair {α : Type} (a : α) : List α → Prop
  | x :: y :: t => ¬ (x = a ∧ y = a) ∧ NoPair a (y :: t)
  | _ => True

theorem splitL_noPair {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ (l : List α), NoPair a l → splitL [a, a] l = [l]
  | [], _ => splitL_nil _
  | [x], _ => splitL_short _ _ (by simp)
  | x :: y :: t, h => by
    simp only [NoPair] at h
    rw [splitL_cons]
    have hn : ¬ ([a, a] ≠ [] ∧ [a, a].isPrefixOf (x :: y :: t) = true) := by
      rintro ⟨_, hp⟩
      simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at hp
      exact h.1 ⟨hp.1.symm, hp.2.1.symm⟩
    simp only [hn, ↓reduceIte]
    rw [splitL_noPair a (y :: t) h.2]
    rfl

theorem noPair_of_not_mem {α : Type} (a : α) : ∀ (l : List α), a ∉ l → NoPair a l
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: t, h => by
    simp only [List.mem_cons, not_or] at h
    refine ⟨fun hx => h.1 hx.1.symm, noPair_of_not_mem a (y :: t) ?_⟩
    simp only [List.mem_cons, not_or]
    exact h.2

theorem noPair_cons {α : Type} (a x : α) (r : List α) (hr : NoPair a r)
    (hh : x = a → ∀ y, r.head? = some y → y ≠ a) : NoPair a (x :: r) := by
  cases r with
  | nil => trivial
  | cons y t =>
    exact ⟨fun h => hh h.1 y rfl h.2, hr⟩

theorem noPair_append {α : Type} (a : α) :
    ∀ (l r : List α), a ∉ l → NoPair a r → NoPair a (l ++ r)
  | [], _, _, hr => hr
  | x :: l, r, hl, hr => by
    simp only [List.mem_cons, not_or] at hl
    rw [List.cons_append]
    exact noPair_cons a x _ (noPair_append a l r hl.2 hr) (fun hx => absurd hx.symm hl.1)

theorem noPair_intercalate {α : Type} (a : α) :
    ∀ (Gs : List (List α)), (∀ G ∈ Gs, G ≠ [] ∧ a ∉ G) →
      NoPair a ([a].intercalate Gs) ∧ ∀ y, ([a].intercalate Gs).head? = some y → y ≠ a
  | [], _ => ⟨trivial, by simp⟩
  | [G], h => by
    rw [List.intercalate_singleton]
    have hG := h G List.mem_cons_self
    refine ⟨noPair_of_not_mem a G hG.2, ?_⟩
    intro y hy he
    subst he
    exact hG.2 (List.mem_of_head? hy)
  | G :: H :: rest, h => by
    rw [List.intercalate_cons_cons]
    have hG := h G List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := noPair_intercalate a (H :: rest) (fun K hK => h K (List.mem_cons_of_mem _ hK))
    refine ⟨?_, ?_⟩
    · rw [List.append_assoc, List.singleton_append]
      exact noPair_append a G _ hG.2 (noPair_cons a a _ ih1 (fun _ => ih2))
    · intro y hy he
      subst he
      obtain ⟨g, gs, rfl⟩ := List.exists_cons_of_ne_nil hG.1
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hy
      exact hG.2 (by rw [hy]; exact List.mem_cons_self)

/-! ## The words read back -/

theorem mapM_groupB : ∀ ws : List Nat, (∀ w ∈ ws, w < 65536) →
    (ws.map wordText).mapM groupB = some (ws.map (fun w => [w]))
  | [], _ => rfl
  | w :: ws, h => by
    have hs := wordText_spec w (h w List.mem_cons_self)
    rw [List.map_cons, List.mapM_cons, mapM_groupB ws (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have h46 : (46 : UInt8) ∉ wordText w := fun hm => by
      have := hs.2.2.1; rw [List.contains_iff_mem.2 hm] at this; simp at this
    simp [groupB, h46, hs.2.2.2.1, List.singleton]

theorem flatten_singletons (ws : List Nat) : (ws.map (fun w => [w])).flatten = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [ih]

/-- RFC 4291 section 2.2: eight 16-bit words written as `canonicalHost`
writes them (`hexText`, ":" between) are read back by `ipv6B` as the same
words. -/
theorem ipv6B_render (ws : List Nat) (h8 : ws.length = 8) (hw : ∀ w ∈ ws, w < 65536) :
    ipv6B ([58].intercalate (ws.map wordText)) = some ws := by
  have hG : ∀ G ∈ ws.map wordText, G ≠ [] ∧ (58 : UInt8) ∉ G := by
    intro G hG
    obtain ⟨w, hwm, rfl⟩ := List.mem_map.1 hG
    have := wordText_spec w (hw w hwm)
    exact ⟨this.1, this.2.1⟩
  have hne0 : ws ≠ [] := by intro h; rw [h] at h8; simp at h8
  have hne : ws.map wordText ≠ [] := by simpa using hne0
  obtain ⟨init, last, hws⟩ : ∃ init last, ws = init ++ [last] :=
    ⟨ws.dropLast, ws.getLast hne0, (List.dropLast_append_getLast hne0).symm⟩
  have hz : [58].intercalate (ws.map wordText) ≠ [] := by
    obtain ⟨w, ws', rfl⟩ := List.exists_cons_of_ne_nil hne0
    have := (wordText_spec w (hw w List.mem_cons_self)).1
    cases ws' with
    | nil => simpa using this
    | cons v vs =>
      rw [List.map_cons, List.map_cons, List.intercalate_cons_cons]
      intro h; simp at h
  have hsplit : splitL [58] ([58].intercalate (ws.map wordText)) =
      init.map wordText ++ [wordText last] := by
    rw [splitL_one, List.splitOn_intercalate _ (fun G hG' => (hG G hG').2) hne, hws,
      List.map_append]
    rfl
  have hside : ipv6SideB true ([58].intercalate (ws.map wordText)) = some ws := by
    rw [ipv6SideB_split true _ hz _ _ hsplit,
      mapM_groupB init (fun w hw' => hw w (by rw [hws]; exact List.mem_append_left _ hw'))]
    have hs := wordText_spec last (hw last (by rw [hws]; simp))
    have h46 : (46 : UInt8) ∉ wordText last := fun hm => by
      have := hs.2.2.1; rw [List.contains_iff_mem.2 hm] at this; simp at this
    simp [lastB, h46, hs.2.2.2.1, flatten_singletons, hws, List.singleton]
  unfold ipv6B
  rw [splitL_noPair 58 _ (noPair_intercalate 58 _ hG).1]
  simp [hside, h8]

theorem map_chr_intercalate (L : List (List UInt8)) :
    ([58].intercalate L).map chr = [':'].intercalate (L.map (List.map chr)) := by
  rcases L with _ | ⟨G, L⟩
  · rfl
  · induction L generalizing G with
    | nil => simp
    | cons H L ih =>
      rw [List.intercalate_cons_cons, List.map_cons, List.map_cons, List.intercalate_cons_cons,
        List.map_append, List.map_append, ih H]
      rfl

/-- The canonical text of the words, as `canonicalHost` writes it between
the brackets, is `uriString` of its octets. -/
theorem render_eq (ws : List Nat) (hw : ∀ w ∈ ws, w < 65536) :
    String.intercalate ":" (ws.map hexText) = uriString ([58].intercalate (ws.map wordText)) := by
  rw [uriString_eq, ← String.ofList_toList (s := String.intercalate ":" (ws.map hexText))]
  congr 1
  rw [String.toList_intercalate, map_chr_intercalate, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro w hwm
  simp only [Function.comp]
  rw [(wordText_spec w (hw w hwm)).2.2.2.2, hexText, String.toList_ofList]

/-- When `ipv6Words` reads the words `ws` from a host's octets
(`uriString y`), it reads the same `ws` back from their text, eight
`hexText` words with ":" between. -/
theorem render_parses (y : List UInt8) (ws : List Nat)
    (h : ipv6Words (uriString y) = some ws) :
    ipv6Words (String.intercalate ":" (ws.map hexText)) = some ws := by
  rw [ipv6Words_eq] at h
  obtain ⟨h8, hw⟩ := ipv6B_lt y ws h
  rw [render_eq ws hw, ipv6Words_eq]
  exact ipv6B_render ws h8 hw

/-! ## `canonicalHost` itself -/

/-- The text between the brackets of a host's octets. -/
theorem inner_uriString (x : List UInt8) :
    String.ofList ((uriString x).toList.drop 1 |>.dropLast) = uriString ((x.drop 1).dropLast) := by
  simp [uriString_eq, List.map_dropLast]

theorem bracket_toList (s : String) : ("[" ++ s ++ "]").toList = '[' :: s.toList ++ [']'] := by
  simp [String.toList_append]

/-- `canonicalHost` of any bracketed text. -/
theorem canonicalHost_bracket (s : String) :
    canonicalHost ("[" ++ s ++ "]") = match ipv6Words s with
      | some ws => "[" ++ String.intercalate ":" (ws.map hexText) ++ "]"
      | none => "[" ++ s ++ "]" := by
  have hs : ("[" ++ s ++ "]").startsWith "[" = true := by
    rw [String.startsWith_string_iff, bracket_toList]
    exact ⟨s.toList ++ [']'], rfl⟩
  have he : ("[" ++ s ++ "]").endsWith "]" = true := by
    rw [show ("[" ++ s ++ "]").endsWith "]" = ("[" ++ s ++ "]").toSlice.endsWith "]" from rfl,
      String.Slice.endsWith_string_iff, String.copy_toSlice, bracket_toList]
    exact ⟨'[' :: s.toList, by simp⟩
  have hin : String.ofList (("[" ++ s ++ "]").toList.drop 1 |>.dropLast) = s := by
    rw [bracket_toList]
    simp
  unfold canonicalHost
  simp only [hs, he, Bool.and_self, ↓reduceIte]
  rw [hin]
  cases ipv6Words s <;> rfl

/-- RFC 3986 section 3.2.2, RFC 4291 section 2.2, RFC 9113 section 9.1.1:
when `canonicalHost` reads the words `ws` from a bracketed host, the text
it writes between the brackets is read back by `ipv6Words` as the same
`ws`. So the key a host gets (`originKey`), which is also what the
certificate check of `ReuseAllowed` and `AuthoritiesChecked` receives,
names the same address. -/
theorem canonicalHost_parses (x : List UInt8) (ws : List Nat)
    (hb : ((uriString x).startsWith "[" && (uriString x).endsWith "]") = true)
    (h : ipv6Words (String.ofList ((uriString x).toList.drop 1 |>.dropLast)) = some ws) :
    ∃ inner, canonicalHost (uriString x) = "[" ++ inner ++ "]" ∧ ipv6Words inner = some ws := by
  refine ⟨String.intercalate ":" (ws.map hexText), ?_, ?_⟩
  · unfold canonicalHost
    simp only [hb, ↓reduceIte]
    rw [h]
  · rw [inner_uriString] at h
    exact render_parses _ ws h

/-- Every host: `canonicalHost` changes nothing it has already written. -/
theorem canonicalHost_idem (x : List UInt8) :
    canonicalHost (canonicalHost (uriString x)) = canonicalHost (uriString x) := by
  by_cases hb : ((uriString x).startsWith "[" && (uriString x).endsWith "]") = true
  · cases h : ipv6Words (String.ofList ((uriString x).toList.drop 1 |>.dropLast)) with
    | none =>
      have hk : canonicalHost (uriString x) = uriString x := by
        unfold canonicalHost
        simp only [hb, ↓reduceIte]
        rw [h]
      rw [hk, hk]
    | some ws =>
      obtain ⟨inner, hk, hi⟩ := canonicalHost_parses x ws hb h
      have hk' : canonicalHost (uriString x) =
          "[" ++ String.intercalate ":" (ws.map hexText) ++ "]" := by
        unfold canonicalHost
        simp only [hb, ↓reduceIte]
        rw [h]
      have hr : ipv6Words (String.intercalate ":" (ws.map hexText)) = some ws := by
        rw [inner_uriString] at h
        exact render_parses _ ws h
      rw [hk', canonicalHost_bracket, hr]
  · have hk : canonicalHost (uriString x) = uriString x := by
      unfold canonicalHost
      simp only [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [hk, hk]

end Http2EngineHost

#print axioms Http2EngineHost.ipv6B_render
#print axioms Http2EngineHost.render_parses
#print axioms Http2EngineHost.canonicalHost_bracket
#print axioms Http2EngineHost.canonicalHost_parses
#print axioms Http2EngineHost.canonicalHost_idem
