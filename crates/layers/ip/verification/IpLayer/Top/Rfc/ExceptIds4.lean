import IpLayer.Top.Rfc.IpMeetsRfcAux
import IpLayer.Lemmas.Id4.Counted
import LayerRfc.OtherRuns
import RfcFormIpAcquisitionCompletion

/-! # From the runs without the IPv4 Identification rule to those with the counters' rule

The proofs about IP work on `Whole.wholeAnyIds4`, `rfc/ip`'s host with the IPv4 Identification rule
left out. Here the rule comes back as `Ipv4IdentificationCounted`, over the counters the host itself
picks (`ipIdCounter`): every log a related state has reached meets it (`IpRestable.counted`), and so
does every way the host comes to rest from there (`IpRestable.finish`), so the layer meets
`Whole.wholeExceptIds4` (`ip_meets_rfc_exceptIds4`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The counter the host of `config` draws a datagram's IPv4 Identification from, by its source,
destination and protocol: the native bucket under the configured key. -/
noncomputable abbrev ipIdCounter (config : Config) : BitVec 32 → BitVec 32 → Nat → Nat :=
  EndpointsProofs.ipv4IdCounter (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val

/-- `rfc/ip`'s host with the counters' rule for the IPv4 Identification in place of RFC 6864 4.3's. -/
noncomputable abbrev ipRfcIds4 (config : Config) (H : Whole.Hosts) :
    Machines.Rfc Whole.Ev Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  Whole.wholeExceptIds4 Ipv4IdentificationUniqueEach (Ipv4IdentificationCounted (ipIdCounter config)) H
    ipChoices

/-- A run with its record is a run without it. -/
theorem runs_of_ids4 {keeps : Whole.State → Whole.Draws4 → Prop} {H : Whole.Hosts} {l : List Whole.Ev}
    {p : Whole.State × Whole.Draws4}
    (r : Machines.Rfc.Runs (Whole.StartDraws4 H) (Whole.StepDraws4 keeps H ipChoices) l p) :
    IpLayerRuns.Runs H ipChoices l p.1 := by
  induction r with
  | @nil p start =>
      obtain ⟨q, a⟩ := p
      exact .nil ⟨start.1, start.2.1⟩
  | @snoc log p p' e _ step ih =>
      obtain ⟨q, a⟩ := p
      obtain ⟨q', a'⟩ := p'
      exact .snoc ih step.1

/-- A history kept in the counters' form is kept in the form that leaves the rule out. -/
theorem kept_anyIds4 {config : Config} {H : Whole.Hosts} {l : List Whole.Ev} {h : List _}
    (kept : Machines.Calls.Kept (ipRfcIds4 config H) RfcFormIpReading.ipReading l h) :
    Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading l h :=
  { allowed := by
      obtain ⟨-, p, run⟩ := kept.allowed
      exact ⟨p.1, runs_of_ids4 run⟩
    below := kept.below
    above := kept.above
    up := kept.up
    down := kept.down }

/-- A run of a longer log starts with one of the shorter. -/
theorem runs_of_append {Q E : Type} {P : Q → Prop} {step : Q → E → Q → Prop} {l : List E} :
    ∀ (es : List E) {q : Q}, Machines.Rfc.Runs P step (l ++ es) q → ∃ q₀, Machines.Rfc.Runs P step l q₀ := by
  intro es
  induction es using List.reverseRecOn with
  | nil => intro q r; exact ⟨q, by simpa using r⟩
  | append_singleton es e ih =>
    intro q r
    rw [← List.append_assoc] at r
    generalize whole : l ++ es ++ [e] = log at r
    cases r with
    | nil _ => simp at whole
    | snoc before _ =>
      obtain ⟨same, -⟩ := List.append_inj' whole (by simp)
      subst same
      exact ih before

theorem ipRfcIds4_fewer {config : Config} {H : Whole.Hosts} (l : List Whole.Ev)
    (fin : (ipRfcIds4 config H).Finished l) : (Whole.wholeAnyIds4 H ipChoices).Finished l := by
  obtain ⟨-, ⟨p, run, owed, reasm, held⟩, time⟩ := fin
  refine ⟨⟨p.1, runs_of_ids4 run, owed, reasm, held⟩, ?_⟩
  intro pre e post q t eq before at' late
  subst eq
  obtain ⟨p₀, before'⟩ := runs_of_append _ run
  exact time pre e post p₀ t rfl before' at' (IpLayerRuns.overdue_runs before (runs_of_ids4 before') late)

theorem ipRfcIds4_controls {config : Config} {H : Whole.Hosts} (l : List Whole.Ev) (b : Whole.Below)
    (c : (Whole.wholeAnyIds4 H ipChoices).controlOnly l b) : (ipRfcIds4 config H).controlOnly l b :=
  fun p run => c p.1 (runs_of_ids4 run)

/-- The host picks its counters by the key it was built with. -/
theorem ipIdCounter_eq
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (hc : GatewayOf c₀ c)
    (inv : IpInv0 mem c e4 e6 g4 g6 s q) :
    ipIdCounter c₀ = EndpointsProofs.ipv4IdCounter s.host.ident4.key 64 := by
  have same : c.ipv4_id_key = c₀.ipv4_id_key := by
    unfold GatewayOf at hc
    rw [hc]
  rw [ipIdCounter, inv.ident4Key, same, IpEffect.id4_BUCKETS_eq]
  rfl

/-- The run of a restable log meets the rule of the counters the host picks. -/
theorem IpRestable.counted
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {l : List Whole.Ev} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {q : Whole.State} (hc : GatewayOf c₀ c) (run : DrawsRun H ct l q)
    (inv : IpInv0 mem c e4 e6 g4 g6 s q) : CountedRun H ct (ipIdCounter c₀) l q := by
  rw [ipIdCounter_eq hc inv]
  exact run.counted inv.sent4Ids.counted inv.sent4Ids.ordered

/-- What the counters' rule asks at the log of a related state: the RFC allows it. -/
theorem IpRestable.allowed
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {l : List Whole.Ev} (r : IpRestable mem H c₀ e4 g4 g6 ct l) :
    (ipRfcIds4 c₀ H).Allowed l := by
  obtain ⟨c, e6, s, q, hc, run, -, inv⟩ := r
  obtain ⟨a, runs⟩ := (IpRestable.counted hc run inv).rfc
  exact ⟨Whole.leftOutIds4_uniqueEach H ipChoices, _, runs⟩

theorem finished_of_counted {config : Config} {H : Whole.Hosts} {ct : Whole.State → Prop}
    {l : List Whole.Ev} {q : Whole.State} (run : CountedRun H ct (ipIdCounter config) l q)
    (owed : q.owed = []) (reasm : q.reasm = []) (held : q.held = none)
    (time : IpLayerRuns.OnTimeLog H ipChoices l) : (ipRfcIds4 config H).Finished l := by
  obtain ⟨a, runs⟩ := run.rfc
  exact ⟨Whole.leftOutIds4_uniqueEach H ipChoices, ⟨_, runs, owed, reasm, held⟩,
    fun pre e post p t eq before at' => time pre e post p.1 t eq (runs_of_ids4 before) at'⟩

/-- From a restable log the host comes to rest under the counters' rule whenever it does with none. -/
theorem IpRestable.finish
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {l : List Whole.Ev} {t : Nat} (r : IpRestable mem H c₀ e4 g4 g6 ct l)
    (rec : (Whole.wholeAnyIds4 H ipChoices).Recoverable l t) : (ipRfcIds4 c₀ H).Recoverable l t := by
  obtain ⟨c, e6, s, q, hc, run, now, inv⟩ := r
  obtain ⟨time, due⟩ := not_overdue_of_recoverable_sound H l q run.runs (fun k r m _ => inv.sound k r m) t rec
  obtain ⟨ext, q', own, from', fin, keep⟩ := drain_of_not_overdue mem H c e4 e6 g4 g6 s l q now run.runs inv
    time t due (CountedRun H ct (ipIdCounter c₀))
    (countedRun_drainKeeps (hostOf_mdl_pos c e4 e6 g4 g6) owedFrameOk_atomic)
    (IpRestable.counted hc run inv)
  exact ⟨ext, own, from', finished_of_counted keep fin.owed_nil fin.reasm_nil fin.held_none fin.on_time⟩

/-- An arrival that holds a datagram is on time under the counters' rule. -/
theorem IpHeldRests.finish
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {l : List Whole.Ev} {now : U64}
    (r : IpHeldRests mem H c₀ e4 g4 g6 ct now l)
    (rec : (Whole.wholeAnyIds4 H ipChoices).Recoverable l ((Whole.wholeAnyIds4 H ipChoices).clock l now)) :
    (ipRfcIds4 c₀ H).Recoverable l ((Whole.wholeAnyIds4 H ipChoices).clock l now) := by
  obtain ⟨es, own, at', time, rest⟩ := r
  obtain ⟨ext, own', from', fin⟩ := rest.finish (time rec)
  refine ⟨es ++ ext, fun e m => (List.mem_append.1 m).elim (own e) (own' e), ?_,
    by rw [← List.append_assoc]; exact fin⟩
  intro e m t ht
  rcases List.mem_append.1 m with m | m
  · exact Nat.le_of_eq (at' e m t ht).symm
  · exact from' e m t ht

/-- An arrival that answers `Held`: its events are on time under the counters' rule. -/
theorem ip_arrives_held (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    (hH : HostsOf H c₀ e4 g4 g6)
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} (now : U64)
    (b : fictionet_interface_packets.ToIp (Slice U8)) (hrel : IpRelHosts mem H c₀ e4 g4 g6 ct s l h) :
    let m := Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem
    let r := Whole.wholeAnyIds4 H ipChoices
    m.arrive s now b = ok (.Held, s') →
    ∃ es, r.At (r.clock l now) es ∧
      ((ipRfcIds4 c₀ H).Recoverable l (r.clock l now) → (ipRfcIds4 c₀ H).Recoverable (l ++ es) (r.clock l now)) ∧
      Machines.Calls.HeldThen m r RfcFormIpReading.ipBackUp (IpRelHosts mem H c₀ e4 g4 g6 ct) s' (l ++ es)
        (h ++ [.below b]) now := by
  intro m r ran
  obtain ⟨a, s1, ran', -, ⟨es, goal⟩ | ⟨done, -⟩⟩ := ip_arrives mem H c₀ e4 g4 g6 hH now b hrel
  · rw [ran, Result.ok.injEq, Prod.mk.injEq] at ran'
    obtain ⟨rfl, rfl⟩ := ran'
    refine ⟨es, goal.at_clock, fun rec => ?_, goal.held_then rfl⟩
    have same := Machines.Calls.clock_append_at goal.at_clock
    have fin := (goal.rests rfl).finish (by
      rw [same]; exact goal.on_time (Machines.Calls.recoverable_of_withRuns ipRfcIds4_fewer rec))
    rwa [same] at fin
  · rw [ran, Result.ok.injEq, Prod.mk.injEq] at ran'
    rw [← ran'.1] at done
    cases done

/-- The empty log is recoverable from time `0`: the host starts at rest. -/
theorem ip_recoverable_empty (config : Config) (H : Whole.Hosts) (hslots : 0 < H.slots₀) :
    (ipRfcIds4 config H).Recoverable [] 0 := by
  let q : Whole.State := { IpLayerBuild.initialWholeState H.slots₀ 1 (six := H.six₀) with
    gateway4 := H.gateway4₀, loopback := H.loopback₀, timeout4 := H.timeout4₀ }
  have start : Whole.StartDraws4 H (q, {}) :=
    ⟨IpLayerBuild.initialWholeState_initial (slots := H.slots₀) (ring := 1) (pmtu4 := 61) (pmtu6 := 61)
      (arenaData4 := none) (six := H.six₀) hslots le_rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  exact ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), Whole.leftOutIds4_uniqueEach H ipChoices,
    ⟨_, .nil start, rfl, rfl, rfl⟩, fun pre e post _ _ eq => by simp at eq⟩

theorem ipRfcIds4_latest {config : Config} {H : Whole.Hosts} (l : List Whole.Ev) :
    (ipRfcIds4 config H).latest l = (Whole.wholeAnyIds4 H ipChoices).latest l :=
  Machines.Calls.withRuns_latest (r := Whole.wholeAnyIds4 H ipChoices) (allowed := (ipRfcIds4 config H).Allowed)
    (finished := (ipRfcIds4 config H).Finished) (control := (ipRfcIds4 config H).controlOnly) l

theorem ipRfcIds4_clock {config : Config} {H : Whole.Hosts} (l : List Whole.Ev) (now : U64) :
    (ipRfcIds4 config H).clock l now = (Whole.wholeAnyIds4 H ipChoices).clock l now :=
  Machines.Calls.withRuns_clock (r := Whole.wholeAnyIds4 H ipChoices) (allowed := (ipRfcIds4 config H).Allowed)
    (finished := (ipRfcIds4 config H).Finished) (control := (ipRfcIds4 config H).controlOnly) l now

/-- Events on time under no Identification rule are on time under the counters' rule, at a related state. -/
theorem IpRelHosts.onTime_ids4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {ct : Whole.State → Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l es : List Whole.Ev} {h : List IpEv} {t t' : Nat}
    (rel : IpRelHosts mem H c₀ e4 g4 g6 ct s (l ++ es) h)
    (time : Machines.Calls.OnTime (Whole.wholeAnyIds4 H ipChoices) l es t t') :
    Machines.Calls.OnTime (ipRfcIds4 c₀ H) l es t t' :=
  time.withRuns ipRfcIds4_fewer rel.restable.finish

/-- **The IP layer meets `rfc/ip` with the counters' rule**: `ip_meets_rfc_aux` over
`Whole.wholeExceptIds4`, the counter the host's own. -/
theorem ip_meets_rfc_exceptIds4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    (hH : HostsOf H c₀ e4 g4 g6) :
    Machines.Calls.MeetsRfc (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (IpLayerTop.ipTransportApi mem) (ipRfcIds4 c₀ H)
      RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack
      RfcFormIpReading.ipBackUp (IpRelHosts mem H c₀ e4 g4 g6 ct)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true :=
  (ip_meets_rfc_aux mem H c₀ e4 g4 g6 hH).withRuns
    (fun rel => rel.restable.allowed) ipRfcIds4_fewer
    (fun {s l h w} rel wake never rec quiet => by
      obtain ⟨c, e6, hc, q, hrq⟩ := rel
      exact ip_quiet_end mem hrq.inv wake never fun owed reasm =>
        finished_of_counted (IpRestable.counted hc hrq.runs hrq.inv.toIpInv0) owed reasm hrq.inv.heldNone
          (not_overdue_of_recoverable mem H c e4 e6 g4 g6 s l q hrq.runsInit hrq.inv _ rec).1)
    ipRfcIds4_controls (fun rel => rel.restable.finish)
    (fun now b rel ran => ip_arrives_held mem H c₀ e4 g4 g6 hH now b rel ran)

end IpLayerTop
