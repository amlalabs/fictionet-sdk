import StackProofs.Top.Glue.PollUdpRetainedSourceNative
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Sim.Emit
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Effect.Unsendable
import StackProofs.Top.Glue.UdpStackHolds
import UdpLayer.Top.PullIdle

/-! Standalone head-selection primitive, native source/wait predicates,
downstream `emit`/`unsent`/`deferred` outcomes, and `RetainedCheckSourcesReceipt`
selection bridge for retained queued UDP sends after `Udp.check_sources`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedSourceHead

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
abbrev uRowsCont (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

abbrev udpPrepare (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem
abbrev udpEmit (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem
abbrev udpUnsent (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem
abbrev udpDeferred (mem : memory.Memory UM U P Rows Addr) :=
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem

/-- Standalone head-selection primitive decoupled from the post-drain frame:
a state `s0` with free report slot (`send_error = none`) whose native sender
selection at `now` yields `(s, some at_)` at a non-empty socket row carrying a
`RetainedSendEntry` under target configuration `cNew`. -/
structure RetainedSelectedHead (mem : memory.Memory UM U P Rows Addr)
    (cOld cNew : Cfg) (s0 s : UdpState) (n at_ : Usize) (now : U64)
    (sock : Socket U P) (m' : Meta) (rest : List Meta)
    (met : Slice Meta) (pay : Slice U8) (ps : Udp.Host.PendingSend) : Prop where
  sendError0 : s0.send_error = none
  sendError : s.send_error = none
  config : SimConfig mem cNew s.source4 s.source6 s.size4_max s.size6_max
    s.addresses
  bootMode : s.bootstrap.mode = cNew.boot
  memBoot : mem.BOOTSTRAP = ok cNew.boot
  count : (uRowsCont mem).count s.rows = ok n
  atLt : at_.val < n.val
  rowAt : (uRowsCont mem).row s.rows at_ = ok (some sock)
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m' :: rest) met pay
  entry : ∃ m, RetainedSendEntry cOld cNew pay.val m m' ps
  select : (if s0.deferred_at = core.num.U64.MAX then do
      let at1 ← Udp.next_sender mem s0
      ok (s0, at1)
    else do
      let (at1, u2) ← Udp.next_sender_maybe_deferred mem s0 now
      ok (u2, at1)) = ok (s, some at_)

/-- A retained head keeps the address family established by its original admission. -/
theorem RetainedSelectedHead.sameFamily {mem : memory.Memory UM U P Rows Addr}
    {cOld cNew : Cfg} {s0 s : UdpState} {n at_ : Usize} {now : U64}
    {sock : Socket U P} {m' : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps) :
    same_family m'.local m'.remote = ok true := by
  obtain ⟨_, entry⟩ := h.entry
  cases entry.status with
  | bootstrapActive _ _ boot _ => exact same_family_of_bootSend boot.boot_send
  | bootstrapRevoked _ _ revoked _ => exact same_family_of_bootSend revoked.boot.boot_send
  | ordinaryHeldCurrent _ _ _ family _ _ _ _ => exact family
  | ordinaryHeldImplicitDrift _ _ _ family _ _ _ _ _ _ => exact family
  | ordinaryLost _ _ _ family _ _ _ _ => exact family

private theorem reach_mod (a n i : Nat) (hi : i < n) :
    ∃ k, k < n ∧ (a + k) % n = i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hr : a % n < n := Nat.mod_lt a hn
  refine ⟨(i + n - a % n) % n, Nat.mod_lt _ hn, ?_⟩
  have h1 : a % n + (i + n - a % n) = i + n := by omega
  calc (a + (i + n - a % n) % n) % n
      = (a % n + (i + n - a % n) % n) % n := by rw [Nat.add_mod, Nat.mod_mod]
    _ = ((a % n) % n + (i + n - a % n) % n) % n := by rw [Nat.mod_mod]
    _ = (a % n + (i + n - a % n)) % n := by rw [← Nat.add_mod]
    _ = i := by rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem clear_deferred_raw (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsOk (uRowsCont mem)) {s : UdpState} {n : Usize}
    (hCnt : (uRowsCont mem).count s.rows = ok n) :
    ∃ rows', Udp.clear_deferred mem s = ok { s with rows := rows', deferred_at := core.num.U64.MAX } ∧
      ClearDeferredLoopOut mem s.rows n 0#usize rows' := by
  obtain ⟨rows', hcl⟩ := clear_deferred_loop_spec mem hRows n n.val 0#usize s.rows
    (by simp) (by simp) hCnt
  refine ⟨rows', ?_, hcl⟩
  unfold Udp.clear_deferred
  simp [hCnt, hcl.loop]

private theorem next_sender_raw (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsOk (uRowsCont mem)) {s : UdpState} {n : Usize}
    (hCnt : (uRowsCont mem).count s.rows = ok n) :
    ∃ r : Option Usize, Udp.next_sender mem s = ok r ∧
      match r with
      | some at_ => at_.val < n.val ∧ ∃ sock, (uRowsCont mem).row s.rows at_ = ok (some sock) ∧
          sock.tx.len ≠ 0#usize
      | none => ∀ i sock, i.val < n.val → (uRowsCont mem).row s.rows i = ok (some sock) →
          sock.tx.len = 0#usize := by
  have hrow : ∀ i, ∃ o, (uRowsCont mem).row s.rows i = ok o := fun i => by
    obtain ⟨o, _, hA⟩ := hRows.law.agree s.rows i; exact ⟨o, hA.row⟩
  set a0 : Usize := if s.turn < n then s.turn else 0#usize with ha0
  obtain ⟨r, hr, hm⟩ := next_sender_loop_spec (X := UM) mem s.rows n a0.val
    hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
      simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
      rw [Nat.mod_eq_of_lt]; rw [ha0]; split
      · scalar_tac
      · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
  have hns : Udp.next_sender mem s = ok r := by
    unfold Udp.next_sender; simp only [hCnt, bind_ok]
    rw [show (if s.turn < n then ok s.turn else ok 0#usize : Result Usize) = ok a0 by
      rw [ha0]; split <;> rfl, bind_ok]
    exact hr
  refine ⟨r, hns, ?_⟩
  rcases r with _ | at_
  · intro i sock hi hsi
    obtain ⟨k, hk, hkv⟩ := reach_mod a0.val n.val i.val hi
    exact hm k (by simp) hk i hkv.symm sock hsi
  · exact ⟨hm.below, hm.queued⟩

/-- Direct bridge from `RetainedCheckSourcesReceipt` (`s'.send_error = none`) at
any timestamp `now`: native sender selection succeeds without `Sim cNew`, and
either every row is empty or deferred at `now`, or it selects a non-empty row
packaged as a `RetainedSelectedHead` with its exact tagged and RFC queue
position. -/
theorem retainedCheckSourcesReceipt_select_head_position (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    (hErr : s'.send_error = none) (now : U64) :
    ∃ (s1 : UdpState) (r : Option Usize),
      (if s'.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender mem s'
          ok (s', at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now
          ok (u2, at1)) = ok (s1, r) ∧
      match r with
      | none =>
          ∀ i sock, i.val < n.val → (uRowsCont mem).row s1.rows i = ok (some sock) →
            sock.tx.len = 0#usize ∨
              (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true)
      | some at_ =>
          ∃ sock m' rest met pay ps,
            RetainedSelectedHead mem cOld cNew s' s1 n at_ now sock m' rest met pay ps ∧
            (pendingAtRow at_ tagged).head? = some ps ∧
            ∃ pre post, tagged = pre ++ (at_, ps) :: post ∧ pendingAtRow at_ pre = [] ∧
              q.udp.sending = pre.map (fun entry => entry.2.taken) ++
                ps.taken :: post.map (fun entry => entry.2.taken) := by
  have mkHead : ∀ (s1 : UdpState) (at_ : Usize) (sock1 : Socket U P),
      s1.send_error = none →
      SimConfig mem cNew s1.source4 s1.source6 s1.size4_max s1.size6_max s1.addresses →
      s1.bootstrap.mode = cNew.boot → (uRowsCont mem).count s1.rows = ok n →
      at_.val < n.val → (uRowsCont mem).row s1.rows at_ = ok (some sock1) → sock1.tx.len ≠ 0#usize →
      (∃ sock', (uRowsCont mem).row s'.rows at_ = ok (some sock') ∧ sock1.tx = sock'.tx) →
      (if s'.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender mem s'
          ok (s', at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now
          ok (u2, at1)) = ok (s1, some at_) →
      ∃ sock m' rest met pay ps,
        RetainedSelectedHead mem cOld cNew s' s1 n at_ now sock m' rest met pay ps ∧
        (pendingAtRow at_ tagged).head? = some ps ∧
        ∃ pre post, tagged = pre ++ (at_, ps) :: post ∧ pendingAtRow at_ pre = [] ∧
          q.udp.sending = pre.map (fun entry => entry.2.taken) ++
            ps.taken :: post.map (fun entry => entry.2.taken) := by
    intro s1 at_ sock1 hse1 hcfg1 hbm1 hcnt1 hatLt hrow1 hne ⟨sock', hrow', htxEq⟩ hsel
    obtain ⟨sock0, _, hrc⟩ := rec.rowSome at_ sock' hatLt hrow'
    obtain ⟨es, es', met, met', pay, _, hV', _, hL1, hL2, _, _, hEntries⟩ := hrc.txReadback
    have hPos : 0 < (pendingAtRow at_ tagged).length := by
      have := hV'.len; rw [← htxEq] at this; rw [hL2] at this; scalar_tac
    cases es with
    | nil => rw [← hL1] at hPos; simp at hPos
    | cons m0 rest0 =>
      cases es' with
      | nil => rw [← hL2] at hPos; simp at hPos
      | cons m0' rest0' =>
        have hEnt0 := hEntries 0 (by simp) (by simp) hPos
        simp only [List.getElem_cons_zero] at hEnt0
        let ps := (pendingAtRow at_ tagged)[0]'hPos
        have hHead : (pendingAtRow at_ tagged).head? = some ps := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPos]
        obtain ⟨pre, post, hTag, hEarlier, _⟩ := pendingAtRow_head_position hHead
        refine ⟨sock1, m0', rest0', met', pay, ps,
          ⟨hErr, hse1, hcfg1, hbm1, rec.boot.mode, hcnt1, hatLt, hrow1, by rw [htxEq]; exact hV',
            ⟨m0, hEnt0⟩, hsel⟩, hHead, pre, post, hTag, hEarlier, ?_⟩
        rw [← rec.agrees, ← rec.queueMap, hTag]
        simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def]
  by_cases hdef : s'.deferred_at = core.num.U64.MAX
  · obtain ⟨r, hns, hfound⟩ := next_sender_raw mem hRows rec.count
    have hsel : (if s'.deferred_at = core.num.U64.MAX then do
        let at1 ← Udp.next_sender mem s'; ok (s', at1)
      else do
        let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now; ok (u2, at1)) = ok (s', r) := by
      simp [hdef, hns]
    refine ⟨s', r, hsel, ?_⟩
    rcases r with _ | at_
    · intro i sock hi hsi; exact Or.inl (hfound i sock hi hsi)
    · obtain ⟨hatLt, sock1, hrow1, hne⟩ := hfound
      exact mkHead s' at_ sock1 hErr rec.config rec.bootstrapMode rec.count hatLt hrow1 hne ⟨sock1, hrow1, rfl⟩ hsel
  · by_cases hnow : now = s'.deferred_at
    · have hrow : ∀ i, ∃ o, (uRowsCont mem).row s'.rows i = ok o := fun i => by
        obtain ⟨o, _, hA⟩ := hRows.law.agree s'.rows i; exact ⟨o, hA.row⟩
      set a0 : Usize := if s'.turn < n then s'.turn else 0#usize with ha0
      obtain ⟨r, hr, hm⟩ := next_sender_deferred_loop_spec (X := UM) mem
        s'.rows n a0.val hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
          simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
          rw [Nat.mod_eq_of_lt]; rw [ha0]; split
          · scalar_tac
          · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
      have hnsd : Udp.next_sender_deferred mem s' = ok r := by
        unfold Udp.next_sender_deferred; simp only [rec.count, bind_ok]
        rw [show (if s'.turn < n then ok s'.turn else ok 0#usize : Result Usize) = ok a0 by
          rw [ha0]; split <;> rfl, bind_ok]
        exact hr
      have hbne : (now != s'.deferred_at) = false := by simp [hnow]
      have hsel : (if s'.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender mem s'; ok (s', at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now; ok (u2, at1)) = ok (s', r) := by
        simp only [hdef, ↓reduceIte]; unfold Udp.next_sender_maybe_deferred; simp [hbne, hnsd]
      refine ⟨s', r, hsel, ?_⟩
      rcases r with _ | at_
      · intro i sock hi hsi
        obtain ⟨k, hk, hkv⟩ := reach_mod a0.val n.val i.val hi
        rcases hm k (by simp) hk i hkv.symm sock hsi with h0 | hd
        · exact Or.inl h0
        · exact Or.inr ⟨hnow.symm, hdef, hd⟩
      · obtain ⟨hatLt, sock1, hrow1, hne, _⟩ := hm
        exact mkHead s' at_ sock1 hErr rec.config rec.bootstrapMode rec.count hatLt hrow1 hne ⟨sock1, hrow1, rfl⟩ hsel
    · obtain ⟨rows1, hcd, hcl⟩ := clear_deferred_raw mem hRows rec.count
      let s1 : UdpState := { s' with rows := rows1, deferred_at := core.num.U64.MAX }
      obtain ⟨r, hns, hfound⟩ := next_sender_raw mem hRows (s := s1) hcl.row_count
      have hbne : (now != s'.deferred_at) = true := by simp [hnow]
      have hsel : (if s'.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender mem s'; ok (s', at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now; ok (u2, at1)) = ok (s1, r) := by
        simp only [hdef, ↓reduceIte]; unfold Udp.next_sender_maybe_deferred; simp [hbne, hcd, s1, hns]
      refine ⟨s1, r, hsel, ?_⟩
      rcases r with _ | at_
      · intro i sock hi hsi; exact Or.inl (hfound i sock hi hsi)
      · obtain ⟨hatLt, sock1, hrow1, hne⟩ := hfound
        have hOrig : ∃ sock', (uRowsCont mem).row s'.rows at_ = ok (some sock') ∧ sock1.tx = sock'.tx := by
          obtain ⟨o0, _, hA⟩ := hRows.law.agree s'.rows at_
          have hAfter := hcl.after at_ (Nat.zero_le _) hatLt
          cases o0 with
          | none => rw [hAfter.1 hA.row] at hrow1; cases Library.ok_inj hrow1
          | some sock' =>
            have hEq := Option.some.inj (Library.ok_inj ((hAfter.2 sock' hA.row).symm.trans hrow1))
            exact ⟨sock', hA.row, by rw [← hEq]⟩
        exact mkHead s1 at_ sock1 hErr rec.config rec.bootstrapMode hcl.row_count hatLt hrow1 hne hOrig hsel

/-- Sender selection with membership in the selected socket's retained queue. -/
theorem retainedCheckSourcesReceipt_select_head (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    (hErr : s'.send_error = none) (now : U64) :
    ∃ (s1 : UdpState) (r : Option Usize),
      (if s'.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender mem s'
          ok (s', at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now
          ok (u2, at1)) = ok (s1, r) ∧
      match r with
      | none =>
          ∀ i sock, i.val < n.val → (uRowsCont mem).row s1.rows i = ok (some sock) →
            sock.tx.len = 0#usize ∨
              (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true)
      | some at_ =>
          ∃ sock m' rest met pay ps,
            RetainedSelectedHead mem cOld cNew s' s1 n at_ now sock m' rest met pay ps ∧
            ps ∈ pendingAtRow at_ tagged := by
  obtain ⟨s1, r, hSelect, hResult⟩ := retainedCheckSourcesReceipt_select_head_position mem hRows rec hErr now
  refine ⟨s1, r, hSelect, ?_⟩
  cases r with
  | none => exact hResult
  | some at_ =>
      obtain ⟨sock, m', rest, met, pay, ps, hHead, hFirst, _⟩ := hResult
      obtain ⟨tail, hQueue⟩ := List.head?_eq_some_iff.mp hFirst
      exact ⟨sock, m', rest, met, pay, ps, hHead, hQueue ▸ List.mem_cons_self⟩

end RetainedSourceHead

#print axioms retainedCheckSourcesReceipt_select_head_position
#print axioms retainedCheckSourcesReceipt_select_head

end StackGlue.Poll
