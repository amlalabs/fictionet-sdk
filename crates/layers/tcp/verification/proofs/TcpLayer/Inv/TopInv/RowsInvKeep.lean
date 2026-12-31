import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Cookie.Tag

/-! # `RowsInv` frame for a step that gives no name

Only an OPEN gives a name and moves `Tcp.generation`. Any other step keeps
the host's generation, adds no name to the host's log and takes none away, so
the clauses on the names and the generation carry over: the step states the
rows' clauses (`RowsBody`) and which old name each name of its log is.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

theorem RowsInv.keep {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config config' : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    (h : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (named : ∀ nm ∈ names (toHostLog l'), nm ∈ names (toHostLog l))
    (body : RowsBody mem laws config' key cookieKey deviceMtu s' cs' l')
    (gen : s'.generation = s.generation := by first | rfl | assumption)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l') := by
      first | exact h.handOffs_complete | assumption)
    (recipient : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs' l' i row inc →
      row.reopen.from_tw = true → hostHandedOff (toHostLog l') cs' (slotRecordId i row) inc = true := by
        first | exact h.handoff_recipient | assumption)
    (floor : HandoffIsnFloor deviceMtu mem laws s' cs' l' := by first | exact h.handoff_isn_floor | assumption)
    (paws : PawsUsed cs' l' := by first | exact h.paws_used | assumption)
    (sends : SendsCovered cs' l' := by first | exact h.sends_covered | assumption)
    (firsts : FirstValues cs' l' := by first | exact h.first_values | assumption)
    (kept : TimerRunsWhileKept cs' l' := by timers_kept)
    (grown : ∃ more, toHostLog l' = toHostLog l ++ more := by
      first | exact ⟨_, toHostLog_append ..⟩ | exact ⟨[], (List.append_nil _).symm⟩) :
    RowsInv mem laws config' key cookieKey deviceMtu s' cs' l' :=
  { body with
    names_given := fun nm member => by rw [gen]; exact h.names_given nm (named nm member)
    gen_given := fun gave => by
      rw [gen] at gave ⊢
      obtain ⟨i, given⟩ := h.gen_given gave
      obtain ⟨more, same⟩ := grown
      exact ⟨i, same ▸ TcpLayerTopFrameToListen.mem_names_append.mpr (.inl given)⟩
    handOffs_complete := complete
    handoff_recipient := recipient
    handoff_isn_floor := floor
    paws_used := paws
    sends_covered := sends
    first_values := firsts
    timers_kept := kept }

/-- An append with no handoff close keeps the paired handoffs of the old log
when record histories and the active row's handoff fields are preserved. -/
theorem RowsInv.keep_of_host_append {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config config' : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {suffix : List (HostEv Msg)} (h : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (namesBack : ∀ n, n ∈ names (toHostLog l') → n ∈ names (toHostLog l))
    (body : RowsBody mem laws config' key cookieKey deviceMtu s' cs l')
    (activeBack : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs l' i row inc →
      ∃ old, ActiveRowInc deviceMtu mem laws s cs l i old inc ∧
        slotRecordId i row = slotRecordId i old ∧ row.reopen = old.reopen)
    (appended : toHostLog l' = toHostLog l ++ suffix)
    (noHandoff : ∀ n x t, HostEv.conn n x ∈ suffix → x.ev ≠ .entry (.wire (.closed t .handOff)))
    (gen : s'.generation = s.generation := by first | rfl | assumption)
    (kept : TimerRunsWhileKept cs l' := by timers_kept) :
    RowsInv mem laws config' key cookieKey deviceMtu s' cs l' :=
  h.keep namesBack body (gen := gen) (kept := kept) (grown := ⟨suffix, appended⟩)
    (paws := h.paws_used.same_records namesBack)
    (sends := h.sends_covered.same_records namesBack)
    (firsts := h.first_values.same_records namesBack)
    (complete := appended.symm ▸ TcpLayerTopFrameToListen.handOffsComplete_append_safe
      h.handOffs_complete noHandoff)
    (recipient := by
      intro i row inc active reopened
      obtain ⟨old, oldActive, recordId, reopen⟩ := activeBack i row inc active
      rw [appended, recordId, hostHandedOff_append_same rfl
        (fun i donor close t _ got closes _ =>
          TcpLayerTopFrameToListen.handOffRecipient_in_prefix h.handOffs_complete noHandoff i donor close t got closes)
        (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) inc (List.mem_of_getLast? oldActive.2.2.1)]
      exact h.handoff_recipient i old inc oldActive (by rw [← reopen]; exact reopened))
    (floor := by
      intro i twNm x t at_ row inc y active close closed _ paired recipient unsent
      obtain ⟨old, oldActive, recordId, reopen⟩ := activeBack at_ row inc active
      rw [appended] at close paired recipient ⊢
      have nextBefore := TcpLayerTopFrameToListen.handOffRecipient_in_prefix
        h.handOffs_complete noHandoff i twNm x t close closed
      have before : i < (toHostLog l).length := by omega
      rw [List.getElem?_append_left before] at close
      rw [recordId, List.getElem?_append_left nextBefore] at paired
      rw [recordId, List.take_append_of_le_length (Nat.le_of_lt nextBefore)] at recipient
      rw [reopen, List.take_append_of_le_length (Nat.le_of_lt before)]
      exact h.handoff_isn_floor i twNm x t at_ old inc y oldActive close closed nextBefore
        paired recipient unsent)

/-- The active row frame when the call log and record histories stay fixed. -/
theorem RowsInv.keep_same_history {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config config' : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (h : RowsInv mem laws config key cookieKey deviceMtu s cs l) (body : RowsBody mem laws config' key cookieKey deviceMtu s' cs l)
    (activeBack : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs l i row inc →
      ∃ old, ActiveRowInc deviceMtu mem laws s cs l i old inc ∧
        slotRecordId i row = slotRecordId i old ∧ row.reopen = old.reopen)
    (gen : s'.generation = s.generation := by first | rfl | assumption) :
    RowsInv mem laws config' key cookieKey deviceMtu s' cs l :=
  h.keep_of_host_append (suffix := []) (fun _ named => named) body activeBack
    (by rw [List.append_nil]) (fun _ _ _ gone => nomatch gone) gen

/-- A fresh name does not change the completed handoffs of existing rows. -/
theorem RowsInv.fresh_name_handoff_frame {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm : Nat} {tg : Tagged Msg}
    (h : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (fresh : nm ∉ names (toHostLog l))
    (grown : toHostLog l' = toHostLog l ++ [.conn nm tg])
    (ordinary : ∀ t, tg.ev ≠ .entry (.wire (.closed t .handOff)))
    (same : ∀ n ∈ names (toHostLog l), cs' n = cs n)
    (activeBack : ∀ j row inc, ActiveRowInc deviceMtu mem laws s' cs' l' j row inc →
      (slotRecordId j row = nm ∧ row.reopen.from_tw = false) ∨
      ActiveRowInc deviceMtu mem laws s cs l j row inc) :
    TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l') ∧
    (∀ j row inc, ActiveRowInc deviceMtu mem laws s' cs' l' j row inc → row.reopen.from_tw = true →
      hostHandedOff (toHostLog l') cs' (slotRecordId j row) inc = true) ∧
    HandoffIsnFloor deviceMtu mem laws s' cs' l' := by
  have noHandoff : ∀ n x t, HostEv.conn n x ∈ ([.conn nm tg] : List (HostEv Msg)) →
      x.ev ≠ .entry (.wire (.closed t .handOff)) := by
    intro n x t listed
    obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp listed)
    exact ordinary t
  refine ⟨grown.symm ▸ TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne h.handOffs_complete ordinary, ?_, ?_⟩
  · intro j row inc active reopened
    rcases activeBack j row inc active with ⟨_, clear⟩ | old
    · rw [clear] at reopened
      cases reopened
    · have records := same _ old.2.2.2.in_names
      rw [grown, hostHandedOff_append_same records
        (fun i donor x t _ got closed _ =>
          TcpLayerTopFrameToListen.handOffRecipient_in_prefix h.handOffs_complete noHandoff i donor x t got closed)
        (fun i donor x t _ got _ => by rw [same _ (mem_names_of_conn_mem (List.mem_of_getElem? got))])
        (fun i _ n member => by
          unfold recordAt
          rw [same _ (TcpLayerTopHandshakeHostLog.mem_names_take member)])
        inc (by rw [records]; exact List.mem_of_getLast? old.2.2.1)]
      exact h.handoff_recipient j row inc old reopened
  · intro i donor x t j row inc y active close closed _ paired chosen unsent
    rw [grown] at close paired chosen ⊢
    have nextBefore := TcpLayerTopFrameToListen.handOffRecipient_in_prefix
      h.handOffs_complete noHandoff i donor x t close closed
    have before : i < (toHostLog l).length := by omega
    rw [List.getElem?_append_left before] at close
    rw [List.getElem?_append_left nextBefore] at paired
    rw [List.take_append_of_le_length (Nat.le_of_lt nextBefore)] at chosen
    rcases activeBack j row inc active with ⟨nameEq, _⟩ | old
    · rw [nameEq] at paired
      exact (fresh (mem_names_of_conn_mem (List.mem_of_getElem? paired))).elim
    · rw [same _ old.2.2.2.in_names] at chosen
      rw [List.take_append_of_le_length (Nat.le_of_lt before),
        same _ (mem_names_of_conn_mem (List.mem_of_getElem? close))]
      exact h.handoff_isn_floor i donor x t j row inc y old close closed nextBefore paired chosen unsent

end TcpLayerTopInv
