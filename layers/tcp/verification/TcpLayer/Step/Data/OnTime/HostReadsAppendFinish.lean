import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.EndpointFinish.ValidFinishEntry
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.OnTime.ExtendOwn
import TcpLayer.Lemmas.Data.OnTime.ReadyToFinish
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv (Msg)
open TcpLayerTopRecoverable
open TcpLayerTopDataEndpointFinish TcpLayerTopDataKept

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataOnTime

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {Message : Type}

/-! # Finishing a live record keeps `HostReads` (`TcpLayerTopDataOnTime`)

`hostReads_append_finish`: extending a live record's last incarnation by a
`ValidFinishEntry` suffix preserves `HostReads`. It is the batch frame
`TcpLayerTopTimersTickReads.hostReads_append_entries` for the finish tags: the
extended log meets the connection's rules under the host readings before the
step, and no finish entry is an arrival, so the readings after the step are
the same. The incarnation-ordering half (`IncReopens`) and the host-wide
finish are in `HostFinishLiveRecords`.
-/

theorem proj_append (xs ys : List (Entry Message)) :
    proj (xs ++ ys) = proj xs ++ proj ys :=
  List.filterMap_append

theorem names_map_conn (nm : Nat) (xs : List (Tagged Message)) :
    names (xs.map (HostEv.conn nm)) = xs.map (fun _ => nm) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [names, ih]

private theorem phase_append_finish {net : Network} {p : Pair Address} {t : Nat}
    (a : Agreed) (before : List Event) {suf : List (Entry Message)}
    (hvf : ∀ e ∈ suf, ValidFinishEntry net p t e)
    (hrst_only : ∀ tx m, .sent tx m ∈ suf → tx.seg.header.flags.rst = true ∧ tx.seg.isSyn = false) :
    phase a (before ++ proj suf) = phase a before := by
  induction suf using List.reverseRecOn with
  | nil => simp [proj]
  | append_singleton init e ih =>
    rw [proj_append, ← List.append_assoc]
    have hpre := ih (fun x hx => hvf x (List.mem_append_left _ hx))
      (fun tx m hm => hrst_only tx m (List.mem_append_left _ hm))
    rcases (hvf e (List.mem_append_right _ List.mem_cons_self)).2.2.2.2.2 with
      ⟨t0, rfl⟩ | ⟨tx, m, rfl⟩ | ⟨t0, cl, rfl⟩ | ⟨t0, r, rfl⟩
    · change phase a (before ++ proj init ++ []) = _
      rw [List.append_nil]; exact hpre
    · obtain ⟨hrst, hsyn⟩ := hrst_only tx m (List.mem_append_right _ List.mem_cons_self)
      change phase a (before ++ proj init ++ [.sent tx]) = _
      rw [phase_snoc_finish_rst _ _ _ hrst hsyn]; exact hpre
    · change phase a (before ++ proj init ++ [.closed t0 cl]) = _
      rw [phase_snoc_finish_closed]; exact hpre
    · change phase a (before ++ proj init ++ []) = _
      rw [List.append_nil]; exact hpre

private theorem finishEntries_map (es : List (Entry Message)) :
    entries (es.map Ev.entry) = es := by
  induction es with
  | nil => rfl
  | cons a tl ih => simp [entries, ih]

/-- A finish suffix gives the record no TCB it did not hold: its entries open
nothing and leave the phase alone. -/
private theorem tcbs_finish_sub {net : Network} {t : Nat} (pre : List (Inc Message))
    (c : Inc Message) (part : List (Entry Message)) (aw : Option (Awaits Address))
    (hvf : ∀ e ∈ part, ValidFinishEntry net c.pair t e)
    (hrst_only : ∀ tx m, .sent tx m ∈ part → tx.seg.header.flags.rst = true ∧ tx.seg.isSyn = false)
    (k : Nat) (hk : k = part.length) (q : Pair Address)
    (hq : q ∈ (stateOf (pre ++ [TcpLayerTopTimersTickReads.extendMany c (part.map Ev.entry)])
      (total pre + c.own.length + k) aw).tcbs) :
    q ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) aw).tcbs := by
  subst hk
  have hno : ∀ e ∈ part.map Ev.entry, e.isOpen = false := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    rcases (hvf x hx).2.2.2.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have ownLength : c.own.length + part.length =
      (TcpLayerTopTimersTickReads.extendMany c (part.map Ev.entry)).own.length := by
    simp [TcpLayerTopTimersTickReads.extendMany]
  rw [Nat.add_assoc, ownLength] at hq
  unfold stateOf at hq ⊢
  rw [current_last] at hq
  rw [current_last]
  simp only at hq ⊢
  rw [show (TcpLayerTopTimersTickReads.extendMany c (part.map Ev.entry)).carried ++
      (TcpLayerTopTimersTickReads.extendMany c (part.map Ev.entry)).own =
      (TcpLayerTopTimersTickReads.extendMany c (part.map Ev.entry)).log from rfl,
    TcpLayerTopTimersTickReads.extendMany_log] at hq
  rw [show c.carried ++ c.own = c.log from rfl]
  have hag : (TcpLayerTopTimersTickReads.extendMany c (part.map Ev.entry)).agreed = c.agreed := rfl
  have hpair : (TcpLayerTopTimersTickReads.extendMany c (part.map Ev.entry)).pair = c.pair := rfl
  have hpr : proj (entries (c.log ++ part.map Ev.entry)) = proj (entries c.log) ++ proj part := by
    rw [TcpLayerTopRecoverable.entries_append, finishEntries_map]
    exact List.filterMap_append
  rw [hag, hpair, hpr,
    TcpLayerTopTimersTickReads.listens_append_noOpen c.log (part.map Ev.entry) hno,
    TcpLayerTopTimersTickReads.activeOpen_append_noOpen c.log (part.map Ev.entry) hno,
    phase_append_finish c.agreed _ hvf hrst_only] at hq
  cases hend' : ended (proj (entries c.log) ++ proj part)
  · rw [hend'] at hq
    rw [TcpLayerTopTimersTickReads.ended_of_ended_append_false hend']
    exact hq
  · rw [hend'] at hq; simp at hq

/-- **Multi-event finish step through `HostReads`:** appending a `ValidFinishEntry` suffix
(with every `.sent` being a non-SYN RST, and no hand-off close) to record `nm`'s last
incarnation `c` at time `t` preserves `HostReads`, given that the extended log meets the
connection's rules under the host readings of `c` before the step (`hok`). -/
theorem hostReads_append_finish {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {net : Network} {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} {suf : List (Entry Message)}
    (hvf : ∀ e ∈ suf, ValidFinishEntry net c.pair t e)
    (noHardIcmp : ∀ t passive, Entry.wire (.closed t (.hardIcmp passive)) ∉ suf)
    (hrst_only : ∀ tx m, .sent tx m ∈ suf → tx.seg.header.flags.rst = true ∧ tx.seg.isSyn = false)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hnext : nextStart (extendOwn c (suf.map Ev.entry)).toConn = .fresh)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ u, Entry.wire (.closed u .handOff) ∉ suf)
    (issChange : HandoffIssChange L cs nm c (extendOwn c (suf.map Ev.entry)))
    (hok : (extendOwn c (suf.map Ev.entry)).Ok cfgOf secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c))
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [extendOwn c (suf.map Ev.entry)])) :
    let xs : List (Tagged Message) := suf.map (finishEntryToTag c.pair)
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then pre ++ [extendOwn c (suf.map Ev.entry)] else cs n
    HostReads cfgOf secret tolPpm cfg (L ++ xs.map (HostEv.conn nm)) cs' cookies := by
  intro xs cs'
  have hxs_ev : xs.map (·.ev) = suf.map Ev.entry := by
    simp only [xs, List.map_map]
    apply List.map_congr_left
    intro e _; exact finishEntryToTag_ev c.pair e
  have hxs_noCall : ∀ x ∈ xs, x.ev.openCall = none := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [finishEntryToTag_ev]
    rcases (hvf e he).2.2.2.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hxs_time : ∀ x ∈ xs, x.ev.time = some t := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [finishEntryToTag_ev]
    simp only [Ev.time, (hvf e he).2.2.1]
  have hxs_tag : ∀ x ∈ xs, TagOk c.pair x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact finishEntryToTag_tagOk (hvf e he)
  have hxs_evOk : ∀ x ∈ xs, ∀ (cs₀ : Nat → List (Inc Message)) P,
      EvOk cs₀ P (.conn nm x) (cfgOf secret).dropListenSynFin := by
    intro x hx cs₀ P
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rcases (hvf e he).2.2.2.2.2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨t0, cause, rfl⟩ | ⟨_, _, rfl⟩
    · simp [EvOk, finishEntryToTag]
    · simp [EvOk, finishEntryToTag]
    · cases cause with
      | hardIcmp passive => exact False.elim (noHardIcmp t0 passive he)
      | _ => simp [EvOk, finishEntryToTag]
    · simp [EvOk, finishEntryToTag]
  have ordinaryTag : ∀ x ∈ xs, ∀ u, x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro x hx u same
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rw [finishEntryToTag_ev] at same
    exact ordinary u ((Ev.entry.inj same) ▸ he)
  have hrec_nm := hR.1 nm hnm
  have count : (subLog nm L).length = total pre + c.own.length := by
    have length := congrArg List.length hrec_nm.ownEvents
    rw [hcs] at length
    simpa [total] using length
  have updated : cs' nm = pre ++ [extendOwn c (suf.map Ev.entry)] := by simp [cs']
  have currentFrame (i n : Nat) :
      (current (cs' n) (subLog n (L.take i)).length).map key =
      (current (cs n) (subLog n (L.take i)).length).map key := by
    by_cases named : n = nm
    · subst n
      rw [updated, hcs]
      exact TcpLayerTopTimersTickReads.current_key_extendMany c (suf.map Ev.entry) pre _
        (by rw [← count]; exact subLog_take_length_le nm L i)
    · rw [show cs' n = cs n by simp [cs', named]]
  have noReceive : ∀ r m, Entry.received r m ∉ entries (suf.map Ev.entry) := by
    intro r m member
    rw [finishEntries_map] at member
    rcases (hvf _ member).2.2.2.2.2 with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  -- no finish entry is an arrival: the host readings after the step are those before it
  have okAfter : (extendOwn c (suf.map Ev.entry)).Ok cfgOf secret tolPpm cfg
      (hostStaleOffer (L ++ xs.map (HostEv.conn nm)) cs' nm (extendOwn c (suf.map Ev.entry)))
      (hostHandedOff (L ++ xs.map (HostEv.conn nm)) cs' nm (extendOwn c (suf.map Ev.entry))) := by
    refine incOk_extendOwn_no_receive hcs updated hrec_nm rfl rfl rfl rfl rfl
      noReceive complete ?_ currentFrame hok
    intro j donor x time _ outside found closes _
    rw [List.getElem?_append_right outside] at found
    obtain ⟨tag, present, same⟩ := List.mem_map.mp (List.mem_of_getElem? found)
    obtain rfl := (HostEv.conn.inj same).2
    exact (ordinaryTag tag present time closes).elim
  have hevs := TcpLayerTopTimersTickReads.hostReads_append_entries
    (notRebuilt := fun x hx en h => by
      have hmem : x.ev ∈ xs.map (·.ev) := List.mem_map_of_mem hx
      rw [hxs_ev, h] at hmem
      simp at hmem)
    hR hnm hcs xs ht hxs_time
    hxs_tag hxs_noCall hxs_evOk
    (by rw [hxs_ev]; exact fun _ => hnext)
    (fun ys hys _ q hq => by
      have bound : ys.length ≤ suf.length := by
        have le := hys.length_le
        simpa [xs] using le
      have shape : ys.map (·.ev) = (suf.take ys.length).map Ev.entry := by
        have taken : ys = xs.take ys.length := List.prefix_iff_eq_take.mp hys
        conv_lhs => rw [taken]
        simp only [xs, ← List.map_take, List.map_map]
        apply List.map_congr_left
        intro e _; exact finishEntryToTag_ev c.pair e
      rw [shape] at hq
      exact tcbs_finish_sub pre c (suf.take ys.length) _
        (fun e he => hvf e (List.mem_of_mem_take he))
        (fun tx m hm => hrst_only tx m (List.mem_of_mem_take hm))
        ys.length (by rw [List.length_take, Nat.min_eq_left bound]) q hq)
    complete ordinaryTag
    (by rw [hxs_ev]; exact issChange)
    (by rw [hxs_ev]; exact okAfter)
    (by rw [hxs_ev]; exact hre)
  rw [hxs_ev] at hevs
  exact hevs

#print axioms hostReads_append_finish

end TcpLayerTopDataOnTime
