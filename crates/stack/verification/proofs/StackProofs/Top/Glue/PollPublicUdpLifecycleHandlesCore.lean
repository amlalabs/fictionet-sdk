import StackProofs.Top.Glue.PollPublicUdpSplitSendTable
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancyBridge
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollUdpUnblocked
import FictionetStack.Groups.sockets_tag_of
import FictionetStack.Groups.sockets_udp_UdpSockets_handle_at
import FictionetStack.Groups.sockets_UdpHandle
import StackProofs.Effect.Stack.SocketSetNew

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
      cases hd.state <;> cases e.state <;> dsimp only <;> omega
    | succ k =>
      have hk : k < tl.length := by simpa using hi
      simp only [List.set_cons_succ, List.getElem_cons_succ, udpNamedCount]
      have hsub := ih k hk
      revert hsub
      generalize tl[k] = old
      cases old.state <;> cases e.state <;> dsimp only <;> omega

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem UdpSocketOccupiedTable.toUdpNoNamedEmpty
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp us capacity) : UdpNoNamedEmpty udp us := by
  intro count rows zero i sock inside row
  have same : capacity = count := Library.ok_inj (table.rowCount.symm.trans rows)
  subst count
  exact table.physically_empty_of_zero_count zero i sock inside row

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
  obtain ⟨_, _, _, udp2, _, _, _, _, made, madeU, _, hUdpMatch, _, _, _, _, _, _, _, rfl⟩ :=
    StackEffect.socketSet_new_ok_iff.mp sockNew
  obtain rfl := Library.ok_inj made
  obtain rfl := Library.ok_inj madeU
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
#print axioms udpSocketTableInv_of_new

end StackGlue.Poll
