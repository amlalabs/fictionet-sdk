import StackProofs.Effect.Sockets.FinishEgressPoll
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollEgress
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake
import StackProofs.Top.Glue.PollPublicNetListenerHandles
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Effect.Stack.SocketSetNew
import StackProofs.Top.Glue.PollTcpRoomsEnded
import TcpLayer.Top.Wake.Far

/-! # The TCP table between public calls

`TcpTableReady` counts the named sockets by their tags and says that with none
named and nothing pending the TCP layer has no deadline. This file proves it
for a new socket set and carries it through the sweep that ends a poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpTop (TcpClockHigh TcpHostSound tcpRowsDeferred tcp_wake_max_iff)

set_option autoImplicit false

namespace StackGlue.Poll

section

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- How many entries carry a tag. -/
def tcpTagged (es : List sockets.TcpEntry) : Nat := es.countP fun e => decide (e.tag ≠ 0#u64)

/-- The count of named sockets is the number of tags, and only a named entry has one. -/
structure TcpEntriesCounted (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) : Prop where
  read : ∃ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es ∧
    ts.count.val = tcpTagged es.val ∧ ∀ (i : Usize) e, es[i]? = some e → e.state ≠ .Named → e.tag = 0#u64

/-- The TCP half of the socket set between public calls. -/
structure TcpTableReady (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) : Prop where
  entries : TcpEntriesCounted tcp ts
  resting : ts.count = 0#usize → ts.pending = false →
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
      tcp.fictionet_layer_tcpmemoryMemoryInst ts.host = ok core.num.U64.MAX

/-- The table has as many entries as before, and each is in `R` to the one before it. -/
def TcpEntriesRel (tcp : sockets.TcpMemory TM TE B G C O) (R : sockets.TcpEntry → sockets.TcpEntry → Prop)
    (before after : TcpSocks) : Prop :=
  ∀ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok es →
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok es' ∧
      es'.length = es.length ∧ ∀ (i : Usize) e e', es[i]? = some e → es'[i]? = some e' → R e e'

/-- Tags are kept and no entry stops being named. -/
def TcpTagsKept (tcp : sockets.TcpMemory TM TE B G C O) (before after : TcpSocks) : Prop :=
  TcpEntriesRel tcp (fun e e' => e'.tag = e.tag ∧ (e'.state ≠ .Named → e.state ≠ .Named)) before after

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem TcpTagsKept.of_meta {before after : TcpSocks} (same : TcpEntriesMetaEq tcp before after) :
    TcpTagsKept tcp before after := fun es read => by
  obtain ⟨es', read', length, at_⟩ := same es read
  exact ⟨es', read', length, fun i e e' h h' => ⟨(at_ i e e' h h').2.1, fun n => by rw [← (at_ i e e' h h').1]; exact n⟩⟩

/-- An index of a slice as a `Usize`. -/
theorem slice_index_usize {α : Type} (s : Slice α) {i : Nat} (lt : i < s.val.length) : ∃ u : Usize, u.val = i := by
  have bound := s.property
  exact ⟨Usize.ofNatCore i (by
    have : s.val.length ≤ Usize.max := bound
    scalar_tac), by simp⟩

theorem TcpEntriesRel.trans {R : sockets.TcpEntry → sockets.TcpEntry → Prop} (chain : ∀ a b c, R a b → R b c → R a c)
    {a b c : TcpSocks} (first : TcpEntriesRel tcp R a b) (second : TcpEntriesRel tcp R b c) :
    TcpEntriesRel tcp R a c := fun es read => by
  obtain ⟨es1, read1, len1, at1⟩ := first es read
  obtain ⟨es2, read2, len2, at2⟩ := second es1 read1
  refine ⟨es2, read2, len2.trans len1, fun i e e' h h' => ?_⟩
  have lt : i.val < es1.val.length := by
    have : i.val < es2.val.length := (List.getElem?_eq_some_iff.mp h').1
    have : es2.val.length = es1.val.length := len2
    omega
  have mid : es1[i]? = some (es1.val[i.val]'lt) := by
    rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem lt
  exact chain _ _ _ (at1 i _ _ h mid) (at2 i _ _ mid h')

theorem TcpTagsKept.trans {a b c : TcpSocks} (first : TcpTagsKept tcp a b) (second : TcpTagsKept tcp b c) :
    TcpTagsKept tcp a c :=
  TcpEntriesRel.trans (fun _ _ _ one two => ⟨two.1.trans one.1, fun other => one.2 (two.2 other)⟩) first second

/-- Lists of equal tags count the same. -/
theorem tcpTagged_of_tags {a b : List sockets.TcpEntry} (length : b.length = a.length)
    (tags : ∀ (i : Nat) (e e' : sockets.TcpEntry), a[i]? = some e → b[i]? = some e' → e'.tag = e.tag) : tcpTagged b = tcpTagged a := by
  have same : b.map (·.tag) = a.map (·.tag) := by
    apply List.ext_getElem (by simpa using length)
    intro i h1 h2
    simp only [List.getElem_map]
    exact tags i _ _ (List.getElem?_eq_getElem (by simpa using h2)) (List.getElem?_eq_getElem (by simpa using h1))
  have read (l : List sockets.TcpEntry) : tcpTagged l = (l.map (·.tag)).countP fun t => decide (t ≠ 0#u64) := by
    unfold tcpTagged; rw [List.countP_map]; rfl
  rw [read, read, same]

theorem TcpEntriesCounted.keep {before after : TcpSocks} (counted : TcpEntriesCounted tcp before)
    (count : after.count = before.count) (kept : TcpTagsKept tcp before after) : TcpEntriesCounted tcp after := by
  obtain ⟨es, read, counts, unnamed⟩ := counted.read
  obtain ⟨es', read', length, at_⟩ := kept es read
  refine ⟨es', read', ?_, fun i e' h' other => ?_⟩
  · rw [count, counts]
    refine (tcpTagged_of_tags length fun i e e' h h' => ?_).symm
    obtain ⟨u, rfl⟩ := slice_index_usize es (List.getElem?_eq_some_iff.mp h).1
    exact (at_ u e e' h h').1
  · have lt : i.val < es.val.length := by
      have : i.val < es'.val.length := (List.getElem?_eq_some_iff.mp h').1
      have : es'.val.length = es.val.length := length
      omega
    have h : es[i]? = some (es.val[i.val]'lt) := by
      rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem lt
    obtain ⟨tag, named⟩ := at_ i _ e' h h'
    exact tag.trans (unnamed i _ h (named other))

section Sweep

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

/-- Writing one entry leaves every entry in `R` to the one before it, when the new entry is in `R` to
the one it is written over. -/
theorem tcp_entry_written {R : sockets.TcpEntry → sockets.TcpEntry → Prop} (same : ∀ e, R e e) {ts : TcpSocks}
    {es : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {slot : Usize} {next : Option sockets.TcpEntry}
    {after : TcpSocks} (borrowed : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ts.entries = ok (es, back))
    (wrote : after.entries = back (es.set_opt slot next))
    (kept : ∀ e, es[slot]? = some e → ∀ e', next = some e' → R e e') : TcpEntriesRel tcp R ts after :=
    fun es0 read => by
  obtain ⟨esRef, back0, readRef, borrowed0, view⟩ := tcpEntries ts.entries
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (borrowed0.symm.trans borrowed))
  obtain rfl := Library.ok_inj (readRef.symm.trans read)
  have length : (esRef.set_opt slot next).length = esRef.length := by simp [Slice.length]
  refine ⟨esRef.set_opt slot next, by rw [wrote]; exact view _ length, length, fun i e e' h h' => ?_⟩
  cases next with
  | none =>
    rw [slice_set_opt_none_getElem?] at h'
    cases Option.some.inj (h.symm.trans h'); exact same e
  | some new =>
    by_cases eq : i = slot
    · subst eq
      have lt : i.val < esRef.val.length := (List.getElem?_eq_some_iff.mp h).1
      rw [slice_set_opt_some_getElem?_self esRef i new lt] at h'
      cases Option.some.inj h'
      exact kept e h _ rfl
    · rw [slice_set_opt_some_getElem?_ne esRef slot i new (Ne.symm eq)] at h'
      cases Option.some.inj (h.symm.trans h'); exact same e

/-- Writing one entry keeps the tags when the new entry does. -/
theorem tcp_entry_written_tags {ts : TcpSocks} {es : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE}
    {slot : Usize} {next : Option sockets.TcpEntry} {after : TcpSocks}
    (borrowed : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ts.entries = ok (es, back))
    (wrote : after.entries = back (es.set_opt slot next))
    (kept : ∀ e, es[slot]? = some e → ∀ e', next = some e' → e'.tag = e.tag ∧ (e'.state ≠ .Named → e.state ≠ .Named)) :
    TcpTagsKept tcp ts after :=
  tcp_entry_written tcpEntries (fun _ => ⟨rfl, id⟩) borrowed wrote kept

/-- Writing one entry keeps the state, tag and generation of every entry when the new entry does. -/
theorem tcp_entry_written_meta {ts : TcpSocks} {es : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE}
    {slot : Usize} {next : Option sockets.TcpEntry} {after : TcpSocks}
    (borrowed : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ts.entries = ok (es, back))
    (wrote : after.entries = back (es.set_opt slot next))
    (kept : ∀ e, es[slot]? = some e → ∀ e', next = some e' →
      e'.state = e.state ∧ e'.tag = e.tag ∧ e'.generation = e.generation) :
    TcpEntriesMetaEq tcp ts after :=
  tcp_entry_written tcpEntries (fun _ => ⟨rfl, rfl, rfl⟩) borrowed wrote kept

private theorem swept_tags {rows at_ : Usize} {ts res : TcpSocks} (walk : StackEffect.Swept tcp rows at_ ts res) :
    res.count = ts.count ∧ TcpTagsKept tcp ts res := by
  induction walk with
  | over _ => exact ⟨rfl, .of_meta (.refl tcp _)⟩
  | stays _ _ _ _ ih => exact ih
  | @owes _ _ _ s _ _ _ _ _ _ ih =>
    exact ⟨ih.1, (TcpTagsKept.of_meta fun es read => TcpEntriesMetaEq.refl tcp s es read).trans ih.2⟩
  | @frees slot _ _ es _ s _ _ _ leaving _ lent _ ih =>
    obtain ⟨esRef, asked, gone⟩ := StackEffect.tcpSockets_leaving_iff.mp leaving
    obtain ⟨esRef', back0, readRef, borrowed0, _⟩ := tcpEntries s.entries
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (borrowed0.symm.trans lent))
    obtain rfl := Library.ok_inj (readRef.symm.trans asked)
    refine ⟨ih.1, (tcp_entry_written_tags tcpEntries lent rfl fun e h new eq => ?_).trans ih.2⟩
    rw [h] at eq gone
    obtain rfl := Option.some.inj eq
    refine ⟨rfl, fun _ named => ?_⟩
    simp [StackEffect.isLeaving, named] at gone

/-- The sweep that ends a poll keeps the tags and the count. -/
theorem finish_egress_poll_tcp_tags {ss after : Socks} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, after)) :
    after.tcp.count = ss.tcp.count ∧ TcpTagsKept tcp ss.tcp after.tcp := by
  have same {a b : TcpSocks} (count : b.count = a.count) (entries : b.entries = a.entries) :
      b.count = a.count ∧ TcpTagsKept tcp a b :=
    ⟨count, .of_meta fun es read => ⟨es, entries ▸ read, rfl, fun _ _ _ h1 h2 => by
      cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩⟩
  replace run := StackEffect.socketSet_finish_egress_poll_ran run
  obtain ⟨_, _, run, -, -, rfl⟩ := run
  unfold sockets.upper.SocketSet.finish_tcp_poll at run
  cases touched : ss.tcp.touched with
  | false =>
    simp only [touched, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    exact same rfl rfl
  | true =>
    simp only [touched, ↓reduceIte] at run
    obtain ⟨⟨_, _, _⟩, marks, run⟩ := Library.bind_ok_inv run
    have rooms := roomsEnded_metaEq tcpEntries (StackEffect.rooms_ended marks)
    simp only [uncurry_apply_pair] at run
    cases pending : ss.tcp.pending with
    | false =>
      simp only [pending, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, rfl⟩ := run
      exact ⟨rfl, .of_meta rooms⟩
    | true =>
      simp only [pending, ↓reduceIte] at run
      obtain ⟨⟨_, ts⟩, settle, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      obtain ⟨mid, _, sweep, _, last⟩ := StackEffect.tcpSockets_settle_pending_iff.mp settle
      have last : ts.count = mid.count ∧ TcpTagsKept tcp mid ts := by
        rcases last with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact same rfl rfl
      obtain ⟨pulled, rows, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
      obtain ⟨_, count, meta_⟩ := tcpSockets_pull_reports_metaEq tcpEntries pull
      obtain ⟨count', tags⟩ := swept_tags tcpEntries walk
      exact ⟨last.1.trans (count'.trans count), ((TcpTagsKept.of_meta (rooms.trans meta_)).trans tags).trans last.2⟩

end Sweep

section New

private theorem entries_match_loop_spec (rows : Usize) (s s' : Slice sockets.TcpEntry) (at_ : Usize)
    (hLen : s.length = rows.val)
    (hPrev : ∀ (j : Usize), j.val < at_.val → s[j]? = some sockets.TcpEntry.EMPTY)
    (hRun : sockets.tcp.TcpSockets.entries_match_loop rows s at_ = ok s') :
    s'.length = rows.val ∧
    ∀ (j : Usize), j.val < rows.val → s'[j]? = some sockets.TcpEntry.EMPTY := by
  have hInd : ∀ (k : Nat) (s s' : Slice sockets.TcpEntry) (at_ : Usize),
      rows.val - at_.val = k →
      s.length = rows.val →
      (∀ (j : Usize), j.val < at_.val → s[j]? = some sockets.TcpEntry.EMPTY) →
      sockets.tcp.TcpSockets.entries_match_loop rows s at_ = ok s' →
      s'.length = rows.val ∧
      ∀ (j : Usize), j.val < rows.val → s'[j]? = some sockets.TcpEntry.EMPTY := by
    intro k
    induction k with
    | zero =>
      intro s s' at_ hk hL hP hR
      unfold sockets.tcp.TcpSockets.entries_match_loop at hR
      have hNotLt : ¬ (at_ < rows) := by scalar_tac
      simp only [hNotLt, ↓reduceIte] at hR
      obtain rfl := Library.ok_inj hR
      exact ⟨hL, fun j hj => hP j (by omega)⟩
    | succ k ih =>
      intro s s' at_ hk hL hP hR
      unfold sockets.tcp.TcpSockets.entries_match_loop at hR
      have hLt : at_ < rows := by scalar_tac
      simp only [hLt, ↓reduceIte] at hR
      obtain ⟨s1, hUpd, hTail⟩ := Library.bind_ok_inv hR
      obtain ⟨at1, hAdd, hRec⟩ := Library.bind_ok_inv hTail
      have hAt1 : at1.val = at_.val + 1 := by
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [hx] at hAdd; obtain rfl := Library.ok_inj hAdd; exact hxv
      have hS1Len : s1.length = rows.val := by
        have hltS : at_.val < s.length := by omega
        obtain ⟨x, hx, hgetX⟩ := Library.ok_of_spec (Slice.update_spec s at_ sockets.TcpEntry.EMPTY hltS)
        rw [hx] at hUpd; obtain rfl := Library.ok_inj hUpd
        simp [Slice.length, hgetX, hL]
      have hS1Prev : ∀ (j : Usize), j.val < at1.val → s1[j]? = some sockets.TcpEntry.EMPTY := by
        intro j hj
        have hltS : at_.val < s.length := by omega
        obtain ⟨x, hx, hgetX⟩ := Library.ok_of_spec (Slice.update_spec s at_ sockets.TcpEntry.EMPTY hltS)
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

/-- A new socket set names no TCP socket and its TCP layer has no deadline. -/
theorem tcpTableReady_of_new
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {entriesT : TE}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {entriesU : UE}
    {ss : Socks}
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst tcpCfg tcpArenas tcpKey =
      ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst tcp₁ deviceMtu =
      ok tcpHost)
    (new : sockets.SocketSet.new tcp udp id (tcpHost, entriesT) (udpLayer, entriesU) = ok (.Ok ss))
    (sound : TcpHostSound tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host) :
    TcpTableReady tcp ss.tcp := by
  have fields := socket_set_new_fields new
  obtain ⟨_, _, _, _, owed, mask, _, count, countRead, rows⟩ :=
    tcp_new_initial_fields (tcp := tcp) tcpRows startTcp installed onDevice
  refine ⟨⟨?_⟩, fun _ _ => ?_⟩
  · obtain ⟨_, _, t, _, _, _, _, _, made, madeU, matchT, _, _, _, _, _, _, _, _, _, rfl⟩ :=
      StackEffect.socketSet_new_ok_iff.mp new
    obtain rfl := Library.ok_inj made
    obtain rfl := Library.ok_inj madeU
    change ∃ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref t.entries = ok es ∧ _
    unfold sockets.tcp.TcpSockets.entries_match at matchT
    obtain ⟨n, _, matchT⟩ := Library.bind_ok_inv matchT
    obtain ⟨⟨es, back⟩, borrowed, matchT⟩ := Library.bind_ok_inv matchT
    change (if (es.len != n) = true then _ else _) = ok (true, t) at matchT
    split at matchT
    · cases (Library.ok_pair_inj matchT).1
    · rename_i length
      have length : es.length = n.val := by
        have : es.len = n := by simpa only [bne_iff_ne, ne_eq, not_not] using length
        rw [← this]; rfl
      obtain ⟨es1, loop, matchT⟩ := Library.bind_ok_inv matchT
      cases (Library.ok_pair_inj matchT).2
      obtain ⟨len1, empty⟩ := entries_match_loop_spec n es es1 0#usize length
        (fun _ lt => by simp at lt) loop
      obtain ⟨_, _, _, borrowed0, view⟩ := tcpEntries entriesT
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (borrowed0.symm.trans borrowed))
      refine ⟨es1, view _ (len1.trans length.symm), ?_, fun i e h _ => ?_⟩
      · have none : tcpTagged es1.val = 0 := by
          unfold tcpTagged
          rw [List.countP_eq_zero]
          intro e mem
          obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
          obtain ⟨u, rfl⟩ := slice_index_usize es1 lt
          have := empty u (by rw [← len1]; exact lt)
          rw [slice_getElem?_eq_val, List.getElem?_eq_getElem lt] at this
          rw [Option.some.inj this]
          simp [sockets.TcpEntry.EMPTY]
        rw [none]
        have := fields.tcpCount
        exact congrArg UScalar.val this
      · have lt : i.val < es1.val.length := (List.getElem?_eq_some_iff.mp h).1
        have := empty i (by rw [← len1]; exact lt)
        rw [Option.some.inj (h.symm.trans this)]
        simp [sockets.TcpEntry.EMPTY]
  · rw [tcp_wake_max_iff tcp.fictionet_layer_tcpmemoryMemoryInst tcpRows sound]
    obtain ⟨_, _, _, clock, _⟩ := tcp_new_initial_fields (tcp := tcp) tcpRows startTcp installed onDevice
    rw [fields.tcpHostEq]
    refine ⟨owed, fun n i row read lt readRow => ?_⟩
    obtain rfl := Library.ok_inj (countRead.symm.trans read)
    obtain ⟨still, wake⟩ := rows i row lt readRow
    refine ⟨⟨wake, fun marked => ?_, fun owes => by rw [still] at owes; cases owes⟩, fun high => ?_⟩
    · unfold tcpRowsDeferred at marked
      rw [mask] at marked
      exact (bne_iff_ne.mp marked (by apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; simp)).elim
    · unfold TcpClockHigh at high
      rw [clock, TcpLayerTop.far_eq] at high
      exact absurd high (by decide)

end New

end

end StackGlue.Poll
