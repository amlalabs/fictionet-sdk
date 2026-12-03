import IpLayerReassembleBase

/-! # Reassembly: the page layout of the reassembly memory, and what a slot holds

`layers/ip/src/reasm.rs` keeps its octets in one arena: the assembly area
(`HEAD` octets of headers, then `data_max` octets of data) and then `pages`
pages of `PAGE_BYTES` = 580 octets each. A page is its next page (two octets,
little endian), its place in its datagram's data (two octets), `PAGE` = 512
octets of data and one mark octet for each eight of them. A slot names its
first page (`Slot.pages`); its pages form a list through their next pages,
ending at `NO_PAGE` = 65535. A free page carries the index `FREE_PAGE` = 65534.

This file reads that layout: the fields of a page (`pgNext`, `pgIndex`,
`pgMark`, `pgData`), the list of a slot's pages (`pagesOf`), and what the slot
holds through them: the mark of each block (`slotMark`), each data octet
(`slotByte`) and its kept headers (`headBytes`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

/-- Where page `p` starts in the arena: after the assembly area. -/
def pageBase (dm p : Nat) : Nat := 128 + dm + p * 580

/-- The octets the arena needs for `data_max = dm` and `pages` pages (`arena_bytes`). -/
def arenaNat (dm pages : Nat) : Nat := 128 + dm + pages * 580

/-- The value of octet `k`, zero past the end. -/
def rd (bs : List U8) (k : Nat) : Nat := (bs.getD k 0#u8).val

/-- The next page of page `p` (`next_page`). -/
def pgNext (bs : List U8) (dm p : Nat) : Nat :=
  rd bs (pageBase dm p) + 256 * rd bs (pageBase dm p + 1)

/-- The index of page `p` in its datagram's data (`page_index`). -/
def pgIndex (bs : List U8) (dm p : Nat) : Nat :=
  rd bs (pageBase dm p + 2) + 256 * rd bs (pageBase dm p + 3)

/-- Mark `j` (of 64) of page `p`. -/
def pgMark (bs : List U8) (dm p j : Nat) : Nat := rd bs (pageBase dm p + 516 + j)

/-- Data octet `j` (of 512) of page `p`. -/
def pgData (bs : List U8) (dm p j : Nat) : U8 := bs.getD (pageBase dm p + 4 + j) 0#u8

/-- `ps` is the list of pages linked from `s`: each page's next is the one after
it, and the last's is `NO_PAGE`. -/
def Chain (bs : List U8) (dm : Nat) : Nat → List Nat → Prop
  | s, [] => s = 65535
  | s, p :: ps => s = p ∧ p ≠ 65535 ∧ Chain bs dm (pgNext bs dm p) ps

/-- The pages linked from `s`, followed at most `n` times. -/
def chainOf (bs : List U8) (dm : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s => if s = 65535 then [] else s :: chainOf bs dm n (pgNext bs dm s)

/-- The pages of slot `sl`, in their list's order. -/
def pagesOf (bs : List U8) (dm : Nat) (sl : reasm.Slot) : List Nat :=
  chainOf bs dm 65536 sl.pages.val

/-- The page of `ps` holding data page `idx`, if any (`page_of`). -/
def findPage (bs : List U8) (dm : Nat) (ps : List Nat) (idx : Nat) : Option Nat :=
  ps.find? (fun p => pgIndex bs dm p == idx)

/-- Whether block `b` (octets `8 b` to `8 b + 7`) of slot `sl`'s data is marked. -/
def slotMark (bs : List U8) (dm : Nat) (sl : reasm.Slot) (b : Nat) : Bool :=
  match findPage bs dm (pagesOf bs dm sl) (b / 64) with
  | some p => pgMark bs dm p (b % 64) == 1
  | none => false

/-- Octet `pos` of slot `sl`'s data as `assemble` copies it: its page's octet, or
zero when no page holds it. -/
def slotByte (bs : List U8) (dm : Nat) (sl : reasm.Slot) (pos : Nat) : U8 :=
  match findPage bs dm (pagesOf bs dm sl) (pos / 512) with
  | some p => pgData bs dm p (pos % 512)
  | none => 0#u8

/-- The first `n` octets of slot `sl`'s data. -/
def slotData (bs : List U8) (dm : Nat) (sl : reasm.Slot) (n : Nat) : List U8 :=
  (List.range n).map (slotByte bs dm sl)

/-- The headers slot `sl` kept, laid against the end of its `headers`. -/
def headBytes (sl : reasm.Slot) : List U8 := sl.headers.val.drop (128 - sl.head.val)

/-- How many of the first `pages` pages are free. -/
def freeCount (bs : List U8) (dm pages : Nat) : Nat :=
  ((List.range pages).filter (fun p => pgIndex bs dm p == 65534)).length

/-- The assembly area's octets from `128 - head` to `128 + len`: a unit
`assemble` made, `head` octets of headers and `len` of data. -/
def areaBytes (bs : List U8) (head len : Nat) : List U8 := bs.slice (128 - head) (128 + len)

/-! ### Lists of pages -/

theorem chain_noPage_iff {bs : List U8} {dm : Nat} {ps : List Nat} :
    Chain bs dm 65535 ps ↔ ps = [] := by
  cases ps with
  | nil => simp [Chain]
  | cons p ps => simp only [Chain, reduceCtorEq, iff_false]; omega

theorem chainOf_eq {bs : List U8} {dm : Nat} :
    ∀ (ps : List Nat) (s n : Nat), Chain bs dm s ps → ps.length < n → chainOf bs dm n s = ps := by
  intro ps
  induction ps with
  | nil =>
    intro s n hc hn
    cases n with
    | zero => omega
    | succ n => simp only [Chain] at hc; simp [chainOf, hc]
  | cons p ps ih =>
    intro s n hc hn
    cases n with
    | zero => simp at hn
    | succ n =>
      obtain ⟨rfl, hne, hrest⟩ := hc
      simp only [chainOf, hne, ↓reduceIte, List.cons.injEq, true_and]
      exact ih _ _ hrest (by simp at hn; omega)

/-- A list of distinct pages below 65535 is no longer than 65535. -/
theorem nodup_length_le {ps : List Nat} (hnd : ps.Nodup) (hlt : ∀ p ∈ ps, p < 65535) :
    ps.length ≤ 65535 := by
  have hsub : ps.toFinset ⊆ Finset.range 65535 := by
    intro p hp; rw [List.mem_toFinset] at hp; simpa using hlt p hp
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at this
  exact this

/-- The pages of a slot whose list is `ps`: `ps` itself, when its pages are distinct
and below `NO_PAGE`. -/
theorem pagesOf_eq {bs : List U8} {dm : Nat} {sl : reasm.Slot} {ps : List Nat}
    (hc : Chain bs dm sl.pages.val ps) (hnd : ps.Nodup) (hlt : ∀ p ∈ ps, p < 65535) :
    pagesOf bs dm sl = ps :=
  chainOf_eq ps _ _ hc (by have := nodup_length_le hnd hlt; omega)

theorem chain_mem_ne {bs : List U8} {dm : Nat} :
    ∀ {ps : List Nat} {s : Nat}, Chain bs dm s ps → ∀ p ∈ ps, p ≠ 65535 := by
  intro ps
  induction ps with
  | nil => intro s _ p hp; simp at hp
  | cons q qs ih =>
    intro s hc p hp
    obtain ⟨_, hne, hrest⟩ := hc
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hne
    · exact ih hrest p hp

theorem rd_lt (bs : List U8) (k : Nat) : rd bs k < 256 := by
  unfold rd; have := (bs.getD k 0#u8).hBounds; simpa [U8.size, U8.numBits] using this

theorem pgNext_le (bs : List U8) (dm p : Nat) : pgNext bs dm p ≤ 65535 := by
  unfold pgNext; have := rd_lt bs (pageBase dm p); have := rd_lt bs (pageBase dm p + 1); omega

theorem pgIndex_le (bs : List U8) (dm p : Nat) : pgIndex bs dm p ≤ 65535 := by
  unfold pgIndex; have := rd_lt bs (pageBase dm p + 2); have := rd_lt bs (pageBase dm p + 3); omega

theorem chain_mem_lt {bs : List U8} {dm : Nat} :
    ∀ {ps : List Nat} {s : Nat}, s ≤ 65535 → Chain bs dm s ps → ∀ p ∈ ps, p < 65535 := by
  intro ps
  induction ps with
  | nil => intro s _ _ p hp; simp at hp
  | cons q qs ih =>
    intro s hs hc p hp
    obtain ⟨rfl, hne, hrest⟩ := hc
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    · exact ih (pgNext_le bs dm _) hrest p hp

theorem slot_pages_le (sl : reasm.Slot) : sl.pages.val ≤ 65535 := by
  have := sl.pages.hBounds; simp at this; omega

/-- A list read through octets that agree on every page header it visits is the same list. -/
theorem chain_of_agree {bs bs' : List U8} {dm : Nat} :
    ∀ {ps : List Nat} {s : Nat}, Chain bs dm s ps →
      (∀ p ∈ ps, pgNext bs' dm p = pgNext bs dm p) → Chain bs' dm s ps := by
  intro ps
  induction ps with
  | nil => intro s hc _; exact hc
  | cons p ps ih =>
    intro s hc hag
    obtain ⟨hs, hne, hrest⟩ := hc
    refine ⟨hs, hne, ?_⟩
    rw [hag p (List.mem_cons_self ..)]
    exact ih hrest (fun q hq => hag q (List.mem_cons_of_mem _ hq))

/-! ### Octets that agree on a slot's pages -/

/-- Every octet of every page of slot `sl` (as `bs` lists them) is the same in `bs'`. -/
def PagesAgree (bs bs' : List U8) (dm : Nat) (sl : reasm.Slot) : Prop :=
  ∀ p ∈ pagesOf bs dm sl, ∀ k < 580, bs'[pageBase dm p + k]? = bs[pageBase dm p + k]?

theorem rd_of_getElem?_eq {bs bs' : List U8} {k : Nat} (h : bs'[k]? = bs[k]?) :
    rd bs' k = rd bs k := by
  unfold rd; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h]

theorem getD_of_getElem?_eq {bs bs' : List U8} {k : Nat} (h : bs'[k]? = bs[k]?) :
    bs'.getD k 0#u8 = bs.getD k 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h]

/-- Octets that agree on page `p` give it the same header, marks and data. -/
structure PageAgree (bs bs' : List U8) (dm p : Nat) : Prop where
  next : pgNext bs' dm p = pgNext bs dm p
  index : pgIndex bs' dm p = pgIndex bs dm p
  mark : ∀ j < 64, pgMark bs' dm p j = pgMark bs dm p j
  data : ∀ j < 512, pgData bs' dm p j = pgData bs dm p j

theorem pageAgree_of {bs bs' : List U8} {dm p : Nat}
    (h : ∀ k < 580, bs'[pageBase dm p + k]? = bs[pageBase dm p + k]?) : PageAgree bs bs' dm p where
  next := by
    unfold pgNext
    rw [rd_of_getElem?_eq (by simpa using h 0 (by omega)), rd_of_getElem?_eq (h 1 (by omega))]
  index := by
    unfold pgIndex
    rw [rd_of_getElem?_eq (h 2 (by omega)), rd_of_getElem?_eq (h 3 (by omega))]
  mark := fun j hj => by
    unfold pgMark
    rw [show pageBase dm p + 516 + j = pageBase dm p + (516 + j) by omega,
      rd_of_getElem?_eq (h (516 + j) (by omega))]
  data := fun j hj => by
    unfold pgData
    rw [show pageBase dm p + 4 + j = pageBase dm p + (4 + j) by omega,
      getD_of_getElem?_eq (h (4 + j) (by omega))]

theorem findPage_of_agree {bs bs' : List U8} {dm : Nat} {ps : List Nat}
    (hag : ∀ p ∈ ps, pgIndex bs' dm p = pgIndex bs dm p) (idx : Nat) :
    findPage bs' dm ps idx = findPage bs dm ps idx := by
  unfold findPage
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.find?_cons, hag p (List.mem_cons_self ..)]
    split
    · rfl
    · exact ih (fun q hq => hag q (List.mem_cons_of_mem _ hq))

theorem findPage_mem {bs : List U8} {dm : Nat} {ps : List Nat} {idx p : Nat}
    (h : findPage bs dm ps idx = some p) : p ∈ ps ∧ pgIndex bs dm p = idx := by
  unfold findPage at h
  have := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using this⟩

/-- The view of a slot through octets that agree on its pages. -/
structure SlotAgree (bs bs' : List U8) (dm : Nat) (sl : reasm.Slot) : Prop where
  pages : pagesOf bs' dm sl = pagesOf bs dm sl
  mark : ∀ b, slotMark bs' dm sl b = slotMark bs dm sl b
  byte : ∀ pos, slotByte bs' dm sl pos = slotByte bs dm sl pos
  data : ∀ n, slotData bs' dm sl n = slotData bs dm sl n

/-- Octets that agree on a slot's pages agree on everything the slot holds, when its
pages form a list of distinct pages below `NO_PAGE`. -/
theorem slotAgree_of {bs bs' : List U8} {dm : Nat} {sl : reasm.Slot}
    (hc : Chain bs dm sl.pages.val (pagesOf bs dm sl)) (hnd : (pagesOf bs dm sl).Nodup)
    (hag : PagesAgree bs bs' dm sl) : SlotAgree bs bs' dm sl := by
  have hpa : ∀ p ∈ pagesOf bs dm sl, PageAgree bs bs' dm p := fun p hp => pageAgree_of (hag p hp)
  have hlt : ∀ p ∈ pagesOf bs dm sl, p < 65535 := chain_mem_lt (slot_pages_le sl) hc
  have hc' : Chain bs' dm sl.pages.val (pagesOf bs dm sl) :=
    chain_of_agree hc (fun p hp => (hpa p hp).next)
  have hpages : pagesOf bs' dm sl = pagesOf bs dm sl := pagesOf_eq hc' hnd hlt
  have hfind : ∀ idx, findPage bs' dm (pagesOf bs' dm sl) idx = findPage bs dm (pagesOf bs dm sl) idx := by
    intro idx
    rw [hpages]
    exact findPage_of_agree (fun p hp => (hpa p hp).index) idx
  have hmark : ∀ b, slotMark bs' dm sl b = slotMark bs dm sl b := by
    intro b
    unfold slotMark
    rw [hfind]
    split
    · next p hp =>
      rw [(hpa p (findPage_mem hp).1).mark _ (Nat.mod_lt _ (by omega))]
    · rfl
  have hbyte : ∀ pos, slotByte bs' dm sl pos = slotByte bs dm sl pos := by
    intro pos
    unfold slotByte
    rw [hfind]
    split
    · next p hp =>
      rw [(hpa p (findPage_mem hp).1).data _ (Nat.mod_lt _ (by omega))]
    · rfl
  exact ⟨hpages, hmark, hbyte, fun n => by unfold slotData; rw [funext hbyte]⟩

end IpLayerReassemble
