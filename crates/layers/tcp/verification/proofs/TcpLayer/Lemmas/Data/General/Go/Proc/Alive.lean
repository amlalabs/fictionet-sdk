import TcpProtoSpec.SendStream
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Log.KeepAliveNoSegment
import TcpLayer.Lemmas.Row.Reads.ProbeSync
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

/-! # The keep-alive observers of a processed arrival (`TcpLayerTopDataGeneralGoProcAlive`)

A `.process` arrival that carries an ACK, followed by its reaction entries
(`ReactEntry`: RTT samples, urgent reports, congestion records,
`cwndReduced`, loss detections), leaves the record's last log
`procInc inc (.received x m :: es)`. Its protocol events are the old ones,
the receive, and `cwndReduced` events only (`proto_procInc`, `cwndOnly_proj`).

On that log the keep-alive observers of RFC 9293 section 3.8.4 restart:

* `keepAlivesUnanswered_proc`: no keep-alive is unanswered (the processed
  segment answers them all);
* `lastKeepAliveTime_proc`: there is no unanswered keep-alive;
* `probesAnswered_proc`: the zero-window probes are answered exactly when
  the effective window is zero after the receive and some effective
  zero-window probe (RFC 9293 section 3.8.6.1) went before it
  (`effProbeSent`): the receive is a processed ACK after the last one.

`alive_sync_proc` is `RowMatchesInc.alive_sync` of the processed row from
the old row's, for any state the row ends in: the ESTABLISHED, CLOSING,
LAST-ACK and SYN-RECEIVED processing steps all take it. Its row premises are
what the native receive tail leaves: `heard` cleared the unanswered count
and set the heard and keep-alive clocks to now when idle is on, and the
ACK stage answered the probes exactly when the window is zero after a probe.

`settings_reads_proc` and `tw_retransmit_clear_of_state` are the two
settings and TIME-WAIT fields a processed arrival keeps by its frame
(`TcpLayerTopDataGeneralGoAdvTailFields` gives both for the ESTABLISHED
advancing ACK of `TcpLayerTopDataGeneralGoAdvReact.goStep_adv`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopLogKeepAlive
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoProcAlive

/-! ## The observers on the log -/

/-- Protocol events that are all `cwndReduced`
(`TcpLayerTopDataGeneralGoAckObs.CwndOnly`, stated here by its body). -/
abbrev CwndOnly (ws : List Event) : Prop := ∀ e ∈ ws, ∃ t, e = .cwndReduced t

theorem proto_procInc (inc : Inc Msg) (x : Rx) (m : RecvMore) (es : List (Entry Msg)) :
    (procInc inc (.received x m :: es)).proto = inc.proto ++ [.received x] ++ proj es := by
  show proj (entries (procInc inc (.received x m :: es)).log) = proj (entries inc.log) ++ _ ++ _
  rw [procInc_entries, TcpProtoSpec.SendStream.proj_append, List.append_assoc]
  rfl

/-- An observer that ignores one `cwndReduced` ignores them all. -/
theorem of_cwnd {β : Type} (f : List Event → β)
    (hf : ∀ p t, f (p ++ [.cwndReduced t]) = f p) (p ws : List Event) (hws : CwndOnly ws) :
    f (p ++ ws) = f p := by
  induction ws using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w e ih =>
    have hw : CwndOnly w := fun e' he' => hws e' (List.mem_append_left _ he')
    obtain ⟨t, rfl⟩ := hws e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, hf, ih hw]

/-- Entries whose protocol events are all `cwndReduced` carry no segment. -/
theorem noSegment_of_cwndOnly {es : List (Entry Msg)} (hws : CwndOnly (proj es)) :
    ∀ e ∈ es, NoSegment e := by
  intro e he
  refine ⟨fun y m h => ?_, fun r m h => ?_⟩ <;> subst h
  · obtain ⟨t, ht⟩ := hws (.sent y) (List.mem_filterMap.mpr ⟨_, he, rfl⟩)
    cases ht
  · obtain ⟨t, ht⟩ := hws (.received r) (List.mem_filterMap.mpr ⟨_, he, rfl⟩)
    cases ht

theorem probesAnswered_snoc_cwnd (a : Agreed) (p : List Event) (t : Nat) :
    probesAnswered a (p ++ [.cwndReduced t]) = probesAnswered a p :=
  TcpLayerTopTimersUserTimeout.probesAnswered_snoc_nonTxRx a p (.cwndReduced t)
    (fun _ eq => by cases eq) (fun _ eq => by cases eq)

theorem keepAlivesUnanswered_proc (a : Agreed) (p es : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (hact : x.d.action = .process) (hws : CwndOnly (proj es)) :
    keepAlivesUnanswered a (p ++ Entry.received x m :: es) = 0 := by
  rw [← List.singleton_append, ← List.append_assoc,
    of_noSegment (keepAlivesUnanswered a) (keepAlivesUnanswered_snoc_noSegment a) _ es
      (noSegment_of_cwndOnly hws)]
  unfold keepAlivesUnanswered
  rw [prefixes_append_singleton, List.foldl_append]
  simp [hact]

theorem lastKeepAliveTime_proc (a : Agreed) (p es : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (hact : x.d.action = .process) (hws : CwndOnly (proj es)) :
    lastKeepAliveTime a (p ++ Entry.received x m :: es) = none := by
  rw [← List.singleton_append, ← List.append_assoc,
    of_noSegment (lastKeepAliveTime a) (lastKeepAliveTime_snoc_noSegment a) _ es
      (noSegment_of_cwndOnly hws)]
  unfold lastKeepAliveTime
  rw [prefixes_append_singleton, List.foldl_append]
  simp [hact]

theorem probesAnswered_snoc_proc (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true) :
    probesAnswered a (p ++ [.received x]) =
      (adoptedZero a (p ++ [.received x]) && effProbeSent a p) := by
  unfold probesAnswered
  rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  cases hz : adoptedZero a (p ++ [.received x])
  · rfl
  have hopen : opensWindow a p (.received x) = false := by simp [opensWindow, hz]
  simp only [Bool.true_and]
  unfold effProbeSent
  split
  · next empty =>
    have mine : ((withPrefix p).filter (isEffProbeEv a)).getLast? = none := empty
    rw [mine]
  · next last found =>
    have mine : ((withPrefix p).filter (isEffProbeEv a)).getLast? = some last := found
    have hin := (List.mem_filter.mp (List.mem_of_getLast? mine)).1
    have hlen : last.1.length + 1 ≤ (withPrefix p).length := by
      rw [withPrefix_length]
      exact withPrefix_fst_length hin
    rw [mine]
    dsimp only
    rw [List.drop_append_of_le_length hlen, List.any_append, List.any_append]
    simp [hack, hact, hopen]

theorem probesAnswered_proc (a : Agreed) (p ws : List Event) (x : Rx)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true) (hws : CwndOnly ws) :
    probesAnswered a (p ++ [.received x] ++ ws) =
      (adoptedZero a (p ++ [.received x]) && effProbeSent a p) := by
  rw [of_cwnd (probesAnswered a)
    (probesAnswered_snoc_cwnd a) _ ws hws]
  exact probesAnswered_snoc_proc a p x hact hack

theorem rxs_cwnd (ws : List Event) (hws : CwndOnly ws) : rxs ws = [] := by
  induction ws with
  | nil => rfl
  | cons e r ih =>
    obtain ⟨t, rfl⟩ := hws e List.mem_cons_self
    exact ih (fun e' he' => hws e' (List.mem_cons_of_mem _ he'))

theorem rxs_proc (p ws : List Event) (x : Rx) (hws : CwndOnly ws) :
    rxs (p ++ [.received x] ++ ws) = rxs p ++ [x] := by
  have h0 := rxs_cwnd ws hws
  unfold rxs at h0 ⊢
  rw [List.filterMap_append, List.filterMap_append, h0, List.append_nil]
  rfl

/-! ## `alive_sync` of the processed row -/

section Alive

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- **`RowMatchesInc.alive_sync` of a processed ACK arrival's row**, in any
state. `c` is the row before the arrival, with the match `hold` against the
old last log; `c'` the row after the receive tail, `es` the reaction entries.
The row premises are the native tail's:

* `hprobes`: no keep-alive unanswered (`heard` clears the count when idle is
  on; with idle off the keep-alive interval is off, and the count is zero);
* `hheard`: with idle on, `heard` set the heard and keep-alive clocks to now;
* `hforgot`: `heard` cleared the last keep-alive;
* `hzwp`: outside TIME-WAIT, the probes are answered on the row exactly
  when its window is zero after the receive and an effective zero-window
  probe went before it. -/
theorem alive_sync_proc {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hold : Fld.alive_sync.holds deviceMtu lwB lwE l nm c inc)
    (hft : HasFourTuple c.state)
    (hws : CwndOnly (proj es))
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hxt : x.t = c.now.val)
    (hheard_le : c.last_heard.val ≤ c.now.val) (hkaf_le : c.keep_alive_from.val ≤ c.now.val)
    (hidle : c'.idle = c.idle)
    (hprobes : c'.probes_unanswered = 0#u8)
    (hheard : c'.idle = .On → c'.last_heard = c.now ∧ c'.keep_alive_from = c.now)
    (hforgot : c'.last_keep_alive = seq.FAR)
    (hzwp : c'.state ≠ .TimeWait →
      ((c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
        (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
          effProbeSent inc.agreed inc.proto) = true)) :
    Fld.alive_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hproto := proto_procInc inc x m es
  have hagreed : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  dsimp only [Fld.holds] at hold ⊢
  intro _
  rw [hproto, hagreed, procInc_entries]
  obtain ⟨-, hold2, -⟩ := hold hft
  refine ⟨?_, fun hon => ?_, fun htw => ?_, fun _ t0 h0 => ?_, .of_moved hforgot fun hon => ?_⟩
  · rw [keepAlivesUnanswered_proc _ _ _ x m hact hws, hprobes]
    simp
  · obtain ⟨hlh, hkf⟩ := hheard hon
    have hon0 : c.idle = .On := hidle ▸ hon
    obtain ⟨o1, o2, -⟩ := hold2 hon0
    rw [rxs_proc _ _ x hws, lastKeepAliveTime_proc _ _ _ x m hact hws, hlh, hkf]
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun t0 h0 => by cases h0⟩
    · rw [List.filter_append, List.mem_append] at hr
      rcases hr with hr | hr
      · exact (o1 r hr).trans hheard_le
      · rw [List.mem_singleton.mp (List.mem_of_mem_filter hr), hxt]
    · rw [List.filter_append, List.mem_append] at hr
      rcases hr with hr | hr
      · exact (o2 r hr).trans hkaf_le
      · rw [List.mem_singleton.mp (List.mem_of_mem_filter hr), hxt]
  · rw [probesAnswered_proc _ _ _ x hact hack hws]
    exact hzwp htw
  · rw [lastKeepAliveTime_proc _ _ _ x m hact hws] at h0; cases h0
  · rw [(hheard hon).2, ← hxt]
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, trivial, Nat.le_refl _⟩

#print axioms alive_sync_proc

/-! ## The settings and TIME-WAIT fields a processed arrival keeps -/

/-- `RowMatchesInc.settings_reads` of the processed row: the arrival and its
reaction make no SET call (`hes`, which every
`TcpLayerTopDataGeneralGoAckObs.ReactEntry` meets), and the row keeps its
settings. -/
theorem settings_reads_proc {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hold : Fld.settings_reads.holds deviceMtu lwB lwE l nm c inc)
    (hes : ∀ e ∈ es, e.setting = false)
    (hsame : c'.settings = c.settings) :
    Fld.settings_reads.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  dsimp only [Fld.holds] at hold ⊢
  rw [procInc_entries inc (Entry.received x m :: es)]
  apply settingsReads_of_append _ hsame hold
  intro entry found
  rcases List.mem_cons.mp found with rfl | found
  · rfl
  exact hes entry found

#print axioms settings_reads_proc

/-- `RowMatchesInc.tw_retransmit_clear` of a row outside TIME-WAIT. -/
theorem tw_retransmit_clear_of_state {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} (hst : c.state ≠ .TimeWait) :
    Fld.tw_retransmit_clear.holds deviceMtu lwB lwE l nm c inc := fun h => absurd h hst

#print axioms tw_retransmit_clear_of_state

end Alive

end TcpLayerTopDataGeneralGoProcAlive
