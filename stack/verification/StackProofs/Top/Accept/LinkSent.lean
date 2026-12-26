import StackProofs.Top.Accept.CarriedRead
import StackProofs.Top.Accept.DialsTold
import StackProofs.Top.Accept.HopCooled
import StackProofs.Top.Accept.RefusedOwn
import StackProofs.Top.Accept.RunFrames
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Glue.PollNetTraceLinkBareIp

/-! # The frames that Link made went out

`LinkSent g r`: the frames that Link handed down in the records `r` are those the ledger `g` has as sent, and none of Link's
own was refused. The start has it (`LinkSent.start`), and every call keeps it (`LinkSent.step`). With it, an IPv4 hop that
Link waits for was asked for in a frame that went out (`LinkSent.asked`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls LinkLayerForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

/-- What Link handed down is what went, and none of its own frames was refused. -/
structure LinkSent (g : Program) (r : Records) : Prop where
  sent : (downs r.linkEvents).filterMap unitOctets = g.sent.map Prod.snd
  refused : ∀ why frame, .rule (.deviceRefusedOwn why frame) ∉ r.linkLog

theorem LinkSent.start (s : Settings) : LinkSent { limit := s.receiveLimit, now := s.started } {} :=
  ⟨rfl, fun _ _ => List.not_mem_nil⟩

variable {p : PublicProfile} {s : Settings} {n : Nat} {g : Program} {r : Records}

/-- **Every call keeps it.** -/
theorem LinkSent.step {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
    {o : Offsets} {told : Program} {step : Step} {items : List UdpItem} (kept : LinkSent g r)
    (reached : PublicReached p before m) (ordered : call.Ordered m next seen entries calls)
    (there : PublicReached p after next) (limit : g.limit = before.ifaceState.stack.link.receive_limit)
    (ran : RunStepOf call step)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) (tcpNow : Nat) :
    LinkSent (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) where
  sent := by
    obtain ⟨-, went, -⟩ := tells.dials
    simp only [Records.and, Program.after, downs_append, List.filterMap_append, kept.sent,
      wrote_of_frames (run_frames ordered limit ran items), went, List.map_append, List.map_map]
    simp [Function.comp_def]
  refused why frame here := (List.mem_append.mp here).elim (kept.refused why frame)
    (run_refusedOwn reached ordered.valid there items why frame)

/-- Each frame that Link made, by its rules, went out. -/
theorem LinkSent.went {state : p.State} {m : PublicModel p} (kept : LinkSent g r) (reached : PublicReached p state m)
    (records : RecordsOf n m r) {wire : _root_.Link.Bytes} (made : .frame wire ∈ (linkRules s).madeDown r.linkLog) :
    ∃ sent ∈ g.sent, sent.2.map _root_.Link.ofWire = wire := by
  have read := written_read reached.crossed.lower.lower.down
  rw [← records.linkEvents, kept.sent, m.base.linkRfc] at read
  obtain ⟨e, on, down⟩ := List.mem_flatMap.mp made
  rw [records.linkLog] at on
  obtain ⟨own, at_, rfl⟩ := List.mem_map.mp on
  have among : wire ∈ ((linkConfigRfc m.base.linkCfg).madeDown m.linkLog).filterMap frameMade := by
    refine List.mem_filterMap.mpr ⟨.frame wire, List.mem_flatMap.mpr ⟨own, List.mem_of_mem_drop at_, ?_⟩, rfl⟩
    cases own with
    | normal ev => cases ev <;> exact down
    | _ => cases down
  rw [← read, List.map_map] at among
  exact List.mem_map.mp among

/-- A request for `hop` that Link made on an Ethernet went out. -/
theorem LinkSent.asks {state : p.State} {m : PublicModel p} (kept : LinkSent g r) (reached : PublicReached p state m)
    (records : RecordsOf n m r) (holds : HoldsSettings s m) (ether : s.link.bareIp = false)
    {wire : _root_.Link.Bytes} (made : .frame wire ∈ (linkRules s).madeDown r.linkLog) {hop : List UInt8}
    (asks : AskedIn wire hop) : ∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop := by
  obtain ⟨sent, went, rfl⟩ := kept.went reached records made
  have bare := reached.bareIp
  rw [← holds.link, ← holds.medium, ether] at bare
  have medium : s.medium = .Ethernet := by cases is : s.medium <;> simp [is] at bare ⊢
  exact ⟨sent, went, medium ▸ asks.elim (·.asksFor) (·.asksFor)⟩

/-- **An IPv4 hop that Link waits for was asked for in a frame that Link made.** -/
theorem waiting_hop_made {s : Settings} {r : Records} {hop : List UInt8} (waits : LinkWaits s r hop) (four : hop.length = 4)
    (told : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ r.linkLog) :
    s.link.bareIp = false ∧ ∃ wire, .frame wire ∈ (linkRules s).madeDown r.linkLog ∧ RequestFor wire hop := by
  obtain ⟨_, runs, ⟨_, open_⟩ | ⟨_, _, rfl, -⟩⟩ := waits
  · exact unanswered_made runs told open_ four
  · simp at four

/-- **An IPv4 hop that Link waits for was asked for in a frame that went out.** -/
theorem LinkSent.asked {state : p.State} {m : PublicModel p} (kept : LinkSent g r) (reached : PublicReached p state m)
    (records : RecordsOf n m r) (holds : HoldsSettings s m) {hop : List UInt8} (waits : LinkWaits s r hop)
    (four : hop.length = 4) : ∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop :=
  let ⟨ether, _, made, asks⟩ := waiting_hop_made waits four kept.refused
  kept.asks reached records holds ether made (.inl asks)

#print axioms LinkSent.step
#print axioms LinkSent.asked

end StackAccept
