import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollEntryLiveSocket
import FictionetStack.Groups.sockets_tag_of
import FictionetStack.Groups.sockets_udp_UdpSockets_handle_at
import FictionetStack.Groups.sockets_udp_UdpSockets_row_of

/-! # Public UDP socket-table invariant core and constructor base case

Defines `UdpSocketTableInv` over `UdpSockets`, proves `tag_of` injectivity and
non-zero handle tag properties, derives `UdpNoNamedEmpty`,
`PrefixUdp.socketReady`, `row_of` characterization, and stale-generation
rejection, provides reusable frame-preservation lemmas, and establishes the
constructor base case from `Udp.new` and `SocketSet.new`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section TagAndTableInvariant

/-- Slice `Usize` lookup equals underlying list lookup at `i.val`. -/
theorem slice_getElem?_eq_val {α : Type} (s : Slice α) (i : Usize) :
    s[i]? = s.val[i.val]? := rfl

/-- `List.set_opt` with `some x` equals `List.set`. -/
theorem list_set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp [List.set_opt]
  | cons hd tl ih => cases i <;> simp [List.set_opt, ih]

/-- Lookup at the written index of `Slice.set_opt s i (some x)`. -/
theorem slice_set_opt_some_getElem?_self {α : Type} (s : Slice α) (i : Usize) (x : α)
    (hi : i.val < s.val.length) : (s.set_opt i (some x))[i]? = some x := by
  rw [slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_some]
  exact List.getElem?_set_self hi

/-- Lookup at any distinct index of `Slice.set_opt s i (some x)`. -/
theorem slice_set_opt_some_getElem?_ne {α : Type} (s : Slice α) (i j : Usize) (x : α)
    (hne : i ≠ j) : (s.set_opt i (some x))[j]? = s[j]? := by
  rw [slice_getElem?_eq_val, slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_some]
  exact List.getElem?_set_ne (fun h => hne (UScalar.eq_of_val_eq h))

/-- UDP layer `memory.Memory` projected from `sockets.UdpMemory`. -/
abbrev udpMemOf {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst

/-- UDP socket-table `layer.Rows` projected from `sockets.UdpMemory`. -/
abbrev udpRowsOf {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Low 32 bits of `sockets.tag_of set gen` recover `gen` exactly. -/
theorem tag_of_mod_u32 (set gen : U32) {tag : U64}
    (h : sockets.tag_of set gen = ok tag) :
    tag.val % 2 ^ 32 = gen.val := by
  unfold sockets.tag_of at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨hi1, hshl, htail⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj htail
  obtain ⟨sh, hsh, _, hsh_bv⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (UScalar.cast .U64 set) 32#i32 (by scalar_tac) (by scalar_tac))
  obtain rfl := Library.ok_inj (hsh.symm.trans hshl)
  have hsh_eq : sh.bv = (UScalar.cast .U64 set).bv <<< (32 : Nat) := by simpa using hsh_bv
  have hCastGen : (UScalar.cast .U64 gen).val = gen.val := by scalar_tac
  have hLow : ((sh ||| UScalar.cast .U64 gen) : U64).val % 2 ^ 32 =
      ((sh.bv ||| (UScalar.cast .U64 gen).bv).toNat) % 2 ^ 32 := rfl
  rw [hLow, hsh_eq]
  have hMod : (((UScalar.cast .U64 set).bv <<< (32 : Nat)) |||
      (UScalar.cast .U64 gen).bv).toNat % 2 ^ 32 =
      ((UScalar.cast .U64 gen).bv).toNat % 2 ^ 32 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < 32
    · simp only [hi, decide_true, Bool.true_and]
      have h64 : i < 64 := by omega
      change (((UScalar.cast .U64 set).bv <<< (32 : Nat)) |||
          (UScalar.cast .U64 gen).bv).getLsbD i = (UScalar.cast .U64 gen).bv.getLsbD i
      simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show ¬ (32 ≤ i) by omega]
    · simp [hi]
  rw [hMod]
  have hGenVal : ((UScalar.cast .U64 gen).bv).toNat = gen.val := hCastGen
  rw [hGenVal]
  exact Nat.mod_eq_of_lt gen.hBounds

/-- Distinct generations for the same socket set always produce distinct tags. -/
theorem tag_of_inj {set g₁ g₂ : U32} {t₁ t₂ : U64}
    (h₁ : sockets.tag_of set g₁ = ok t₁) (h₂ : sockets.tag_of set g₂ = ok t₂)
    (hne : g₁ ≠ g₂) : t₁ ≠ t₂ := by
  intro heq
  apply hne
  apply UScalar.eq_of_val_eq
  rw [← tag_of_mod_u32 set g₁ h₁, ← tag_of_mod_u32 set g₂ h₂, heq]

/-- Any nonzero generation yields a nonzero handle tag. -/
theorem tag_of_ne_zero {set gen : U32} {tag : U64}
    (h : sockets.tag_of set gen = ok tag) (hgen : gen ≠ 0#u32) :
    tag ≠ 0#u64 := by
  intro hz
  apply hgen
  apply UScalar.eq_of_val_eq
  have hm := tag_of_mod_u32 set gen h
  rw [hz] at hm
  simpa using hm.symm

/-- Number of `Use.Named` entries in a list of UDP entries. -/
def udpNamedCount : List sockets.UdpEntry → Nat
  | [] => 0
  | e :: rest => (match e.state with | .Named => 1 | _ => 0) + udpNamedCount rest

theorem udpNamedCount_eq_zero_iff (l : List sockets.UdpEntry) :
    udpNamedCount l = 0 ↔ ∀ e ∈ l, e.state ≠ sockets.Use.Named := by
  induction l with
  | nil => simp [udpNamedCount]
  | cons hd tl ih =>
    constructor
    · intro h e he
      rcases List.mem_cons.mp he with rfl | htl
      · cases hs : e.state <;> simp [udpNamedCount, hs] at h ⊢
      · have htl0 : udpNamedCount tl = 0 := by
          cases hs : hd.state <;> simp [udpNamedCount, hs] at h <;> omega
        exact ih.mp htl0 e htl
    · intro hall
      have hhd : hd.state ≠ sockets.Use.Named := hall hd List.mem_cons_self
      have htl0 : udpNamedCount tl = 0 := ih.mpr fun e he => hall e (List.mem_cons_of_mem _ he)
      cases hs : hd.state with
      | Free => simp [udpNamedCount, hs, htl0]
      | Leaving => simp [udpNamedCount, hs, htl0]
      | Named => exact (hhd hs).elim

theorem udpNamedCount_set (l : List sockets.UdpEntry) (i : Nat) (e : sockets.UdpEntry)
    (hi : i < l.length) :
    udpNamedCount (l.set i e) + (match (l[i]'hi).state with | .Named => 1 | _ => 0) =
      udpNamedCount l + (match e.state with | .Named => 1 | _ => 0) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, udpNamedCount]
      omega
    | succ k =>
      have hk : k < tl.length := by simpa using hi
      simp only [List.set_cons_succ, List.getElem_cons_succ, udpNamedCount]
      have hsub := ih k hk
      omega

theorem udpNamedCount_congr {l₁ l₂ : List sockets.UdpEntry}
    (hlen : l₁.length = l₂.length)
    (hstate : ∀ (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length),
      (l₁[i]'h1).state = (l₂[i]'h2).state) :
    udpNamedCount l₁ = udpNamedCount l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons _ _ => simp at hlen
  | cons a atail ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      have hab : a.state = b.state := hstate 0 (by simp) (by simp)
      have hbs : udpNamedCount atail = udpNamedCount bs :=
        ih (by simpa using hlen) fun i h1 h2 =>
          hstate (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      simp only [udpNamedCount, hab, hbs]

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Structural invariant of the public `UdpSockets` handle table:
row/entry length agreement, no `Use.Leaving` entries, valid nonzero tags on
named entries, zero tags and empty TX queues on free entries, and exact count
of named entries. -/
structure UdpSocketTableInv (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (us : UdpSocks) : Prop where
  count : ∃ n, (udpRowsOf udp).count us.udp.rows = ok n ∧
    ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
      es.length = n.val ∧
      us.count.val = udpNamedCount es.val ∧
      ∀ (i : Usize) (e : sockets.UdpEntry), i.val < n.val → es[i]? = some e →
        e.state ≠ sockets.Use.Leaving ∧
        (e.state = sockets.Use.Named →
          e.generation ≠ 0#u32 ∧ sockets.tag_of us.set e.generation = ok e.tag ∧ e.tag ≠ 0#u64) ∧
        (e.state = sockets.Use.Free →
          e.tag = 0#u64 ∧
          ∀ sock, (udpRowsOf udp).row us.udp.rows i = ok (some sock) → sock.tx.len = 0#usize)

/-- `UdpSocketTableInv` implies `UdpNoNamedEmpty`: when `count = 0`, every row
has an empty send queue. -/
theorem UdpSocketTableInv.toUdpNoNamedEmpty
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks}
    (inv : UdpSocketTableInv udp us) :
    UdpNoNamedEmpty udp us := by
  intro count hCount hZero i sock hi hRow
  obtain ⟨n, hn, es, _, hLen, hCnt, hEntry⟩ := inv.count
  obtain rfl := Library.ok_inj (hn.symm.trans hCount)
  have hAllNotNamed : ∀ e ∈ es.val, e.state ≠ sockets.Use.Named := by
    apply (udpNamedCount_eq_zero_iff es.val).mp
    rw [← hCnt, hZero]; rfl
  have hiLen : i.val < es.val.length := by rw [← Slice.length, hLen]; exact hi
  have hGet : es[i]? = some (es.val[i.val]'hiLen) := by
    simp [List.getElem?_eq_getElem hiLen]
  obtain ⟨hNotLeav, _, hFree⟩ := hEntry i _ hi hGet
  have hNotNamed := hAllNotNamed _ (List.getElem_mem hiLen)
  cases hs : (es.val[i.val]'hiLen).state with
  | Free => exact (hFree hs).2 sock hRow
  | Named => exact (hNotNamed hs).elim
  | Leaving => exact (hNotLeav hs).elim

/-- `UdpSocketTableInv` directly discharges `PrefixUdp.socketReady`. -/
theorem UdpSocketTableInv.toSocketReady
    {_tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss : Socks} (inv : UdpSocketTableInv udp ss.udp) :
    PrefixUdp.socketReady udp ss := by
  obtain ⟨n, hn, _⟩ := inv.count
  exact ⟨⟨n, hn⟩, inv.toUdpNoNamedEmpty⟩

/-- Under `UdpSocketTableInv`, `row_of` succeeds on any nonzero-tag handle `h`
if and only if `h.row` indexes a `Use.Named` entry carrying `h.tag`. -/
theorem UdpSocketTableInv.row_of_nonzero_tag_iff
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks}
    (inv : UdpSocketTableInv udp us) {h : sockets.UdpHandle} (hNz : h.tag ≠ 0#u64)
    (at_ : Usize) :
    sockets.udp.UdpSockets.row_of udp us h = ok (.Ok at_) ↔
      ∃ n es e,
        (udpRowsOf udp).count us.udp.rows = ok n ∧
        udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
        at_ = UScalar.cast .Usize h.row ∧
        at_.val < n.val ∧
        es[at_]? = some e ∧
        e.state = sockets.Use.Named ∧
        e.tag = h.tag := by
  obtain ⟨n, hn, es, hRef, hLen, _, hEntry⟩ := inv.count
  constructor
  · intro hOk
    unfold sockets.udp.UdpSockets.row_of at hOk
    simp only [lift, hRef, Std.bind_ok, core.slice.Slice.get] at hOk
    cases hGet : es[UScalar.cast .Usize h.row]? with
    | none => rw [hGet] at hOk; cases Library.ok_inj hOk
    | some e =>
      rw [hGet] at hOk
      by_cases hTagEq : e.tag = h.tag
      · simp only [hTagEq, ↓reduceIte] at hOk
        obtain rfl := core.result.Result.Ok.inj (Library.ok_inj hOk)
        have hLt : (UScalar.cast UScalarTy.Usize h.row).val < n.val := by
          rw [← hLen, Slice.length]
          rw [slice_getElem?_eq_val] at hGet
          exact (List.getElem?_eq_some_iff.mp hGet).1
        obtain ⟨hNotLeav, _, hFree⟩ := hEntry _ e hLt hGet
        cases hs : e.state with
        | Named => exact ⟨n, es, e, hn, hRef, rfl, hLt, hGet, hs, hTagEq⟩
        | Free => exact (hNz (hTagEq.symm.trans (hFree hs).1)).elim
        | Leaving => exact (hNotLeav hs).elim
      · simp only [hTagEq, ↓reduceIte] at hOk; cases Library.ok_inj hOk
  · rintro ⟨_, es', e, _, hRef', rfl, _, hGet, _, hTagEq⟩
    unfold sockets.udp.UdpSockets.row_of
    simp only [lift, hRef', Std.bind_ok, core.slice.Slice.get, hGet, hTagEq, ↓reduceIte]

/-- Under `UdpSocketTableInv`, a handle with a nonzero tag from an earlier or
distinct generation is always rejected by `row_of`. -/
theorem UdpSocketTableInv.row_of_rejects_wrong_generation
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks}
    (inv : UdpSocketTableInv udp us) {h : sockets.UdpHandle} {gen : U32}
    (hTag : sockets.tag_of us.set gen = ok h.tag) (hGenNz : gen ≠ 0#u32)
    (hDiff : ∀ es e, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es →
      es[UScalar.cast .Usize h.row]? = some e →
      e.state = sockets.Use.Free ∨ e.generation ≠ gen) :
    sockets.udp.UdpSockets.row_of udp us h = ok (.Err ()) := by
  obtain ⟨n, hn, es, hRef, hLen, _, hEntry⟩ := inv.count
  have hNz := tag_of_ne_zero hTag hGenNz
  unfold sockets.udp.UdpSockets.row_of
  simp only [lift, hRef, Std.bind_ok, core.slice.Slice.get]
  cases hGet : es[UScalar.cast .Usize h.row]? with
  | none => rfl
  | some e =>
    have hLt : (UScalar.cast UScalarTy.Usize h.row).val < n.val := by
      rw [← hLen, Slice.length]
      rw [slice_getElem?_eq_val] at hGet
      exact (List.getElem?_eq_some_iff.mp hGet).1
    obtain ⟨hNotLeav, hNamed, hFree⟩ := hEntry _ e hLt hGet
    have hNe : e.tag ≠ h.tag := by
      cases hs : e.state with
      | Free => rw [(hFree hs).1]; exact hNz.symm
      | Leaving => exact (hNotLeav hs).elim
      | Named =>
        obtain ⟨_, hETag, _⟩ := hNamed hs
        rcases hDiff es e hRef hGet with hF | hNeGen
        · rw [hs] at hF; cases hF
        · exact tag_of_inj hETag hTag hNeGen
    simp [hNe]

/-- Frame preservation of `UdpSocketTableInv`: any update keeping `set`, `count`,
row count, per-entry `(state, tag, generation)`, and empty TX queues on free
rows preserves `UdpSocketTableInv`. -/
theorem UdpSocketTableInv.of_frame
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us us' : UdpSocks}
    (inv : UdpSocketTableInv udp us)
    (hSet : us'.set = us.set) (hCnt : us'.count = us.count)
    (hRowsCnt : (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count us.udp.rows)
    (hEntries : ∀ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es →
      ∃ es', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' ∧
        es'.length = es.length ∧
        ∀ (i : Usize) (e e' : sockets.UdpEntry), es[i]? = some e → es'[i]? = some e' →
          e'.state = e.state ∧ e'.tag = e.tag ∧ e'.generation = e.generation)
    (hFreeTx : ∀ (i : Usize) es e sock',
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es →
      es[i]? = some e → e.state = sockets.Use.Free →
      (udpRowsOf udp).row us'.udp.rows i = ok (some sock') → sock'.tx.len = 0#usize) :
    UdpSocketTableInv udp us' := by
  obtain ⟨n, hn, es, hRef, hLen, hNamed, hEntry⟩ := inv.count
  obtain ⟨es', hRef', hLen', hSame⟩ := hEntries es hRef
  refine ⟨⟨n, hRowsCnt.trans hn, es', hRef', hLen'.trans hLen, ?_, ?_⟩⟩
  · rw [hCnt, hNamed]
    apply udpNamedCount_congr
    · simpa [Slice.length] using hLen'.symm
    · intro idx h1 h2
      have hBound : idx < 2 ^ UScalarTy.Usize.numBits := by
        have := es.property
        have := Nat.two_pow_pos UScalarTy.Usize.numBits
        scalar_tac
      let i : Usize := UScalar.ofNatCore idx hBound
      have hi1 : es[i]? = some (es.val[idx]'h1) := by
        simp [i, List.getElem?_eq_getElem h1]
      have hi2 : es'[i]? = some (es'.val[idx]'h2) := by
        simp [i, List.getElem?_eq_getElem h2]
      exact (hSame i _ _ hi1 hi2).1.symm
  · intro i e' hi hGet'
    have hiLen : i.val < es.val.length := by rw [← Slice.length, hLen]; exact hi
    have hGet : es[i]? = some (es.val[i.val]'hiLen) := by
      simp [List.getElem?_eq_getElem hiLen]
    obtain ⟨hS, hT, hG⟩ := hSame i _ _ hGet hGet'
    obtain ⟨hNotLeav, hNam, hFr⟩ := hEntry i _ hi hGet
    refine ⟨by rw [hS]; exact hNotLeav, ?_, ?_⟩
    · intro hN'
      rw [hS] at hN'
      obtain ⟨hGen, hTag, hNz⟩ := hNam hN'
      exact ⟨by rw [hG]; exact hGen, by rw [hSet, hG, hT]; exact hTag, by rw [hT]; exact hNz⟩
    · intro hF'
      rw [hS] at hF'
      exact ⟨by rw [hT]; exact (hFr hF').1, fun sock' hRow' => hFreeTx i es _ sock' hRef hGet hF' hRow'⟩

/-- Reusable specialization of `of_frame` for operations that touch at most a
single named slot's row and/or metadata fields `(icmp, pending, hop_limit, df_mode)`. -/
theorem UdpSocketTableInv.of_named_slot_update
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {us : UdpSocks} {es : Slice sockets.UdpEntry} {slot : Usize} {eSlot eNew : sockets.UdpEntry}
    {tRows : Rows} {tEntries : UE}
    (inv : UdpSocketTableInv udp us)
    (hRef : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es)
    (hGet : es[slot]? = some eSlot) (hNamed : eSlot.state = .Named)
    (hSameMeta : eNew.state = eSlot.state ∧ eNew.tag = eSlot.tag ∧ eNew.generation = eSlot.generation)
    (hRefNew : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref tEntries =
      ok (es.set_opt slot (some eNew)))
    (hRowsCnt : (udpRowsOf udp).count tRows = (udpRowsOf udp).count us.udp.rows)
    (hOtherRows : ∀ j, j ≠ slot → (udpRowsOf udp).row tRows j = (udpRowsOf udp).row us.udp.rows j) :
    UdpSocketTableInv udp
      { us with udp := { us.udp with rows := tRows }, entries := tEntries } := by
  let esNew := es.set_opt slot (some eNew)
  have hEsLen : esNew.length = es.length := by simp [esNew, Slice.length, Slice.set_opt_val_eq]
  refine inv.of_frame rfl rfl hRowsCnt ?_ ?_
  · intro es' hR'
    obtain rfl := Library.ok_inj (hRef.symm.trans hR')
    refine ⟨esNew, hRefNew, hEsLen, fun i e1 e2 h1 h2 => ?_⟩
    by_cases hEq : i = slot
    · subst hEq
      obtain rfl := Option.some.inj (h1.symm.trans hGet)
      have hLtS : i.val < es.val.length := by
        rw [slice_getElem?_eq_val] at hGet
        exact (List.getElem?_eq_some_iff.mp hGet).1
      have hG : esNew[i]? = some eNew := slice_set_opt_some_getElem?_self es i eNew hLtS
      obtain rfl := Option.some.inj (h2.symm.trans hG)
      exact hSameMeta
    · have hG : esNew[i]? = es[i]? := slice_set_opt_some_getElem?_ne es slot i eNew (Ne.symm hEq)
      rw [hG, h1] at h2
      obtain rfl := Option.some.inj h2.symm
      exact ⟨rfl, rfl, rfl⟩
  · intro i es0 ei sock' hR0 hGi hFi hRi
    obtain rfl := Library.ok_inj (hRef.symm.trans hR0)
    have hNe : i ≠ slot := by
      intro heq; subst heq; obtain rfl := Option.some.inj (hGi.symm.trans hGet)
      rw [hNamed] at hFi; cases hFi
    rw [hOtherRows i hNe] at hRi
    obtain ⟨n, hn, es1, hR1, hLen1, _, hEnt1⟩ := inv.count
    obtain rfl := Library.ok_inj (hRef.symm.trans hR1)
    have hiLt : i.val < n.val := by
      rw [← hLen1, Slice.length]
      rw [slice_getElem?_eq_val] at hGi
      exact (List.getElem?_eq_some_iff.mp hGi).1
    exact ((hEnt1 i ei hiLt hGi).2.2 hFi).2 sock' hRi

/-- Reusable specialization of `of_frame` for operations that touch only a
single named slot's row while leaving `us.entries` completely untouched. -/
theorem UdpSocketTableInv.of_named_row_only
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {us : UdpSocks} {es : Slice sockets.UdpEntry} {slot : Usize} {eSlot : sockets.UdpEntry}
    {tRows : Rows}
    (inv : UdpSocketTableInv udp us)
    (hRef : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es)
    (hGet : es[slot]? = some eSlot) (hNamed : eSlot.state = .Named)
    (hRowsCnt : (udpRowsOf udp).count tRows = (udpRowsOf udp).count us.udp.rows)
    (hOtherRows : ∀ j, j ≠ slot → (udpRowsOf udp).row tRows j = (udpRowsOf udp).row us.udp.rows j) :
    UdpSocketTableInv udp { us with udp := { us.udp with rows := tRows } } := by
  refine inv.of_frame rfl rfl hRowsCnt
    (fun es0 hR0 => ⟨es0, hR0, rfl, fun _ _ _ h1 h2 => by
      obtain rfl := Option.some.inj (h2.symm.trans h1); exact ⟨rfl, rfl, rfl⟩⟩) ?_
  intro i es0 ei sock' hR0 hGi hFi hRi
  obtain rfl := Library.ok_inj (hRef.symm.trans hR0)
  have hNe : i ≠ slot := by
    intro heq; subst heq; obtain rfl := Option.some.inj (hGi.symm.trans hGet)
    rw [hNamed] at hFi; cases hFi
  rw [hOtherRows i hNe] at hRi
  obtain ⟨n, hn, es1, hR1, hLen1, _, hEnt1⟩ := inv.count
  obtain rfl := Library.ok_inj (hRef.symm.trans hR1)
  have hiLt : i.val < n.val := by
    rw [← hLen1, Slice.length]
    rw [slice_getElem?_eq_val] at hGi
    exact (List.getElem?_eq_some_iff.mp hGi).1
  exact ((hEnt1 i ei hiLt hGi).2.2 hFi).2 sock' hRi

end TagAndTableInvariant

section ConstructorBase

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem entries_match_loop_spec (rows : Usize) (s s' : Slice sockets.UdpEntry) (at_ : Usize)
    (hLen : s.length = rows.val)
    (hPrev : ∀ (j : Usize), j.val < at_.val → s[j]? = some sockets.UdpEntry.EMPTY)
    (hRun : sockets.udp.UdpSockets.entries_match_loop rows s at_ = ok s') :
    s'.length = rows.val ∧
    ∀ (j : Usize), j.val < rows.val → s'[j]? = some sockets.UdpEntry.EMPTY := by
  have hInd : ∀ (k : Nat) (s s' : Slice sockets.UdpEntry) (at_ : Usize),
      rows.val - at_.val = k →
      s.length = rows.val →
      (∀ (j : Usize), j.val < at_.val → s[j]? = some sockets.UdpEntry.EMPTY) →
      sockets.udp.UdpSockets.entries_match_loop rows s at_ = ok s' →
      s'.length = rows.val ∧
      ∀ (j : Usize), j.val < rows.val → s'[j]? = some sockets.UdpEntry.EMPTY := by
    intro k
    induction k with
    | zero =>
      intro s s' at_ hk hL hP hR
      unfold sockets.udp.UdpSockets.entries_match_loop at hR
      have hNotLt : ¬ (at_ < rows) := by scalar_tac
      simp only [hNotLt, ↓reduceIte] at hR
      obtain rfl := Library.ok_inj hR
      exact ⟨hL, fun j hj => hP j (by omega)⟩
    | succ k ih =>
      intro s s' at_ hk hL hP hR
      unfold sockets.udp.UdpSockets.entries_match_loop at hR
      have hLt : at_ < rows := by scalar_tac
      simp only [hLt, ↓reduceIte] at hR
      obtain ⟨s1, hUpd, hTail⟩ := Library.bind_ok_inv hR
      obtain ⟨at1, hAdd, hRec⟩ := Library.bind_ok_inv hTail
      have hAt1 : at1.val = at_.val + 1 := by
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [hx] at hAdd; obtain rfl := Library.ok_inj hAdd; exact hxv
      have hS1Len : s1.length = rows.val := by
        have hltS : at_.val < s.length := by omega
        obtain ⟨x, hx, hgetX⟩ := Library.ok_of_spec (Slice.update_spec s at_ sockets.UdpEntry.EMPTY hltS)
        rw [hx] at hUpd; obtain rfl := Library.ok_inj hUpd
        simp [Slice.length, hgetX, hL]
      have hS1Prev : ∀ (j : Usize), j.val < at1.val → s1[j]? = some sockets.UdpEntry.EMPTY := by
        intro j hj
        have hltS : at_.val < s.length := by omega
        obtain ⟨x, hx, hgetX⟩ := Library.ok_of_spec (Slice.update_spec s at_ sockets.UdpEntry.EMPTY hltS)
        rw [hx] at hUpd; obtain rfl := Library.ok_inj hUpd
        by_cases hEq : j.val = at_.val
        · have hjEq : j = at_ := UScalar.eq_of_val_eq hEq
          subst hjEq
          rw [slice_getElem?_eq_val, hgetX, Slice.set_val_eq,
            List.getElem?_set_self (by simpa [Slice.length] using hltS)]
        · have hjLt : j.val < at_.val := by omega
          rw [slice_getElem?_eq_val, hgetX, Slice.set_val_eq, List.getElem?_set_ne (Ne.symm hEq),
            ← slice_getElem?_eq_val]
          exact hP j hjLt
      exact ih s1 s' at1 (by omega) hS1Len hS1Prev hRec
  exact hInd (rows.val - at_.val) s s' at_ rfl hLen hPrev hRun

/-- Constructor base case: `Udp.new` and `SocketSet.new` establish
`UdpSocketTableInv udp ss.udp` with `ss.udp.count = 0`, every entry `Use.Free`
with `generation = 0` and `tag = 0`, and every row having an empty TX queue. -/
theorem udpSocketTableInv_of_new
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {id : U32} {tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (startUdp : Udp.new (udpMemOf udp) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss)) :
    UdpSocketTableInv udp ss.udp ∧
    ∀ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref ss.udp.entries = ok es →
      ∀ (i : Usize), i.val < es.length → es[i]? = some sockets.UdpEntry.EMPTY := by
  have hFields := socket_set_new_fields sockNew
  have hGuards := socket_set_new_udp_entry_guards udpRows startUdp sockNew
  have hTxEmpty : ∀ (n : Usize), (udpRowsOf udp).count ss.udp.udp.rows = ok n →
      ∀ (i : Usize) sock, i.val < n.val → (udpRowsOf udp).row ss.udp.udp.rows i = ok (some sock) →
        sock.tx.len = 0#usize := by
    intro n hn i sock hi hRow
    exact hGuards.2.2.2.1 n hn hFields.udpCount i sock hi hRow
  unfold sockets.SocketSet.new sockets.tcp.TcpSockets.new sockets.udp.UdpSockets.new at sockNew
  simp only [Std.bind_ok] at sockNew
  obtain ⟨⟨b, tcp2⟩, _, sockNew⟩ := Library.bind_ok_inv sockNew
  change (if b = true then _ else _) = ok (core.result.Result.Ok ss) at sockNew
  cases b with
  | false => cases Library.ok_inj sockNew
  | true =>
    simp only [↓reduceIte] at sockNew
    obtain ⟨⟨b1, udp2⟩, hUdpMatch, sockNew⟩ := Library.bind_ok_inv sockNew
    change (if b1 = true then _ else _) = ok (core.result.Result.Ok ss) at sockNew
    cases b1 with
    | false => cases Library.ok_inj sockNew
    | true =>
      simp only [↓reduceIte] at sockNew
      obtain ⟨_, _, sockNew⟩ := Library.bind_ok_inv sockNew
      obtain ⟨_, _, sockNew⟩ := Library.bind_ok_inv sockNew
      obtain ⟨_, _, sockNew⟩ := Library.bind_ok_inv sockNew
      obtain ⟨_, _, sockNew⟩ := Library.bind_ok_inv sockNew
      split at sockNew
      · cases Library.ok_inj sockNew
      · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj sockNew)
        unfold sockets.udp.UdpSockets.entries_match sockets.udp.UdpSockets.rows at hUdpMatch
        obtain ⟨n, hn, hUdpMatch⟩ := Library.bind_ok_inv hUdpMatch
        obtain ⟨es0, back, _, hMut, hView⟩ := entriesLaw udpEntries
        rw [hMut, Std.bind_ok] at hUdpMatch
        change (if (es0.len != n) = true then _ else _) = ok (true, udp2) at hUdpMatch
        split at hUdpMatch
        · cases (Prod.mk.inj (Library.ok_inj hUdpMatch)).1
        · rename_i hNotNe
          have hLen0 : es0.length = n.val := by
            have hEq : es0.len = n := by
              cases h : (es0.len != n)
              · exact of_decide_eq_true (by simpa [bne_iff_ne] using h)
              · exact (hNotNe h).elim
            simpa [Slice.len, Slice.length] using congrArg UScalar.val hEq
          obtain ⟨es1, hLoop, hTail⟩ := Library.bind_ok_inv hUdpMatch
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail)
          obtain ⟨hLen1, hAllEmpty⟩ :=
            entries_match_loop_spec n es0 es1 0#usize hLen0 (fun _ hj => by simp at hj) hLoop
          have hRef1 : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (back es1) = ok es1 :=
            hView es1 (hLen1.trans hLen0.symm)
          have hCntZero : udpNamedCount es1.val = 0 := by
            apply (udpNamedCount_eq_zero_iff es1.val).mpr
            intro e he
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
            have hBound : idx < 2 ^ UScalarTy.Usize.numBits := by
              have := es1.property
              have := Nat.two_pow_pos UScalarTy.Usize.numBits
              scalar_tac
            let j : Usize := UScalar.ofNatCore idx hBound
            have hjv : j.val = idx := UScalar.ofNatCore_val_eq _
            have hj : j.val < n.val := by rw [hjv, ← hLen1]; exact hidx
            have hGet := hAllEmpty j hj
            rw [slice_getElem?_eq_val, hjv, List.getElem?_eq_getElem hidx] at hGet
            rw [Option.some.inj hGet]
            simp [sockets.UdpEntry.EMPTY]
          refine ⟨⟨⟨n, hn, es1, hRef1, hLen1, by simpa using hCntZero.symm, ?_⟩⟩, ?_⟩
          · intro i e hi hGet
            have hEq := Option.some.inj (hGet.symm.trans (hAllEmpty i hi))
            subst hEq
            refine ⟨by simp [sockets.UdpEntry.EMPTY],
              (fun h => by unfold sockets.UdpEntry.EMPTY at h; cases h),
              fun _ => ⟨by unfold sockets.UdpEntry.EMPTY; rfl, fun sock hRow => hTxEmpty n hn i sock hi hRow⟩⟩
          · intro es hRef i hi
            obtain rfl := Library.ok_inj (hRef1.symm.trans hRef)
            exact hAllEmpty i (by rw [← hLen1]; exact hi)

end ConstructorBase

#print axioms tag_of_mod_u32
#print axioms tag_of_inj
#print axioms tag_of_ne_zero
#print axioms UdpSocketTableInv.toUdpNoNamedEmpty
#print axioms UdpSocketTableInv.toSocketReady
#print axioms UdpSocketTableInv.row_of_nonzero_tag_iff
#print axioms UdpSocketTableInv.row_of_rejects_wrong_generation
#print axioms UdpSocketTableInv.of_frame
#print axioms UdpSocketTableInv.of_named_slot_update
#print axioms UdpSocketTableInv.of_named_row_only
#print axioms udpSocketTableInv_of_new

end StackGlue.Poll
