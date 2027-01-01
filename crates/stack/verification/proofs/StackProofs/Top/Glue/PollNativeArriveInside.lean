import IpLayer.Top.Routed.HeadReady
import StackProofs.Top.Glue.PollAnyIpRedirectEvent
import StackProofs.Top.Glue.PollEntryIpNativeCacheClock
import StackProofs.Top.Glue.PollInsideRecord
import StackProofs.Top.Glue.PollIpCallsLog
import StackProofs.Top.Glue.PollNativeIpEgressFixedClock
import StackProofs.Top.Glue.PollWentInside

/-! # What the host sent to itself arrives on IP's record

A transport's datagram to an address of the host has left (`sent`), and arrives before anything else happens. The arrival goes on
the record, and so does its hand-back when the transport refuses it. This holds for both families. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackAccept (arrivedBy arrivalOf)
open StackEffect.Tx (ipMem WroteScratch)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState} {now : U64}
  {was : StackAccept.Turning} {q : Whole.State} {but : List UInt8 → Prop} {limits : fictionet_layer_ip.memory.Limits} {k : Carried}

/-- What a second call at the same time puts on the record is there with what the first one put. -/
theorem OnRecordAt.on (first : OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now s h q was but) :
    ∃ l', IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l' h { st with q } was but ∧ EventTailFrom (IpEvQuiet True) l₀ l'
        ∧
      ∀ {s' : StackDriven.IpState im} {h' q' is}, OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l' { st with q } now s' h' q'
          is but →
        OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now s' h' q' is but := by
  obtain ⟨-, table, es, record, came⟩ := first
  exact ⟨_, record, came.tail, fun ⟨clock, table', more, record', came'⟩ =>
    ⟨clock, table'.trans table, es ++ more, by rw [← List.append_assoc]; exact record', came.append came'⟩⟩

/-- What is written where a packet inside the host has its place is no part of a reassembly. -/
theorem OnRecordAt.scratch (on : OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now s h q was but) {memory : im.Reassembly}
    (written : WroteScratch s memory) :
    OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now { s with reasm := { s.reasm with memory } } h q was but :=
  have ⟨clock, table, es, record, rest⟩ := on
  ⟨clock, table, es, record.scratch written, rest⟩

/-- With no datagram on its way inside the host, IP's clock may go on to `now`, and nothing else happens. This also ends the way of
what arrived and was not handed back. -/
theorem IpNativeUnifiedAt.at_clock (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    (quiet : EventTailFrom (IpEvQuiet True) l₀ l) (free : ∀ now f rest, was ≠ .sent now f rest)
    (behind : s.host.now.val ≤ now.val) (before : now.val < U64.max) :
    ∃ q, q.owed = st.q.owed ∧
      OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now { s with host := { s.host with now } } h q .none but := by
  have at_ := atSt.routedAt
  obtain ⟨age, q, between, owed, record, table, tail, timed, onTime⟩ := atSt.close_aged
      (s' := { s with host := { s.host with now } })
    (es := []) (xs := []) (q' := st.q) (t := now.val) quiet (by rw [List.append_nil]; exact atSt.control.crossed) free
        atSt.control.own.still
    (.idle .nil (IpLayerId4.hostIds_idle rfl behind)) (.nil rfl)
    ⟨⟨rfl, rfl, .nil, .nil⟩, (fun _ no => by cases no), rfl, by simp⟩
    (IpNativeRoutedInv.at_ (atSt.inv.with_now behind before) at_.stored at_.unfinished at_.host at_.anyIp at_.addresses4 at_.routes4
      at_.routes6 atSt.noStale4 atSt.clean6 at_.idKey)
    rfl ⟨.of (keeps_settled StackDriven.ipMem_laws rfl), rfl⟩ rfl rfl rfl behind (fun _ no => by cases no) rfl
    (fun plain _ => by rw [List.append_nil] at plain ⊢; exact atSt.defaultHops plain)
  refine ⟨q, owed, rfl, table, _, by simpa using record, tail, timed, onTime, ?_⟩
  have shows := between.shows (c₀ := c₀)
  exact ipOffTurn_of_silent (c₀ := c₀) (by simpa using shows.down age (.head _)) (by simp [shows.above age (.head _)])

/-- **What the host sent to itself arrives.** The arrival is on the record with its answer. When the layer above hands the datagram
back, that call returns too, and is on the record: the report of it finds its place (`ready`). `turned`: what goes up is what was
sent. If the host owed itself only errors about UDP datagrams, that stays so when it is one, and what it owes that is not for
itself stays (`OwedInside`). -/
theorem IpNativeUnifiedAt.arrives_inside {f : StackBoundary.Frame}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st (.sent now.val f []) but)
        (quiet : EventTailFrom (IpEvQuiet True) l₀ l)
    (within : callNow now = now) (here : s.host.now = now) (ready : HeadReady (ipMem im) now.val s.host)
    (calls : CallsAt (ipMem im) c₀ limits ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ k s st) (counted : k.errors4 = errorTimes4 l)
    {packet : Slice U8} {a host ev address i}
    (after : CallsAt (ipMem im) c₀ limits ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ { k with ids := i, offered := none }
      { s with host } st)
    (ids : RoutedIds c₀ st k.ids (.inHost now.val ev address) st i)
    (run : Host.arrive_local (ipMem im) s.host now packet = ok (a, host))
    (arrives : CameInside (ipMem im) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s st now (arrivalOf f) a host ev address)
    (mtu : (frameKey f).ipv6 = true → 1280 ≤ c₀.mtu.val)
    (turned : ∀ {protocol d}, a = .Up (.Upward (.Transport protocol d)) → arrivedBy now.val ev = .up now.val (wire d.packet.val))
    (aims : ∀ b, st.ToSelf c₀ now.val (aimOf b) → but b) :
    IpLayerTop.routing host = IpLayerTop.routing s.host ∧
      (∃ q, OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now { s with host } (h ++ answer a) q .none but ∧
        (OnlyErrors c₀ st now.val → OnlyErrors c₀ { st with q } now.val) ∧ OwedInside c₀ st { st with q } now.val) ∧
      ∀ {x why}, a = .Up x → RfcFormIpReading.ipBackUp why x →
        ∃ told q, Host.refused_local (ipMem im) host now why = ok told ∧
          OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now { s with host := told }
            (h ++ [.up (.record x), .above (.refusal why)]) q .none but ∧
          ((∀ {protocol d}, x = .Upward (.Transport protocol d) → PlainUdp (wire d.packet.val)) →
            OnlyErrors c₀ st now.val → OnlyErrors c₀ { st with q } now.val) ∧ OwedInside c₀ st { st with q } now.val := by
  have kept := (arrive_local_rests run)
  have clock : host.now = now := by
    have low := kept.1.clock
    have high := kept.1.late
    exact UScalar.eq_of_val_eq (by rw [here] at low high; omega)
  have untold : ipEvolvedAbove c₀ (.normal ev) = [] := by
    obtain ⟨_, _, move, -⟩ := arrives.step.inside
    exact above_of_below move.about arrives.below
  have timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At now.val [.inHost now.val ev address] := fun e member t when => by
    rw [List.mem_singleton.mp member] at when
    exact (Option.some.inj when).symm
  have record := atSt.goes_on (es := [.inHost now.val ev address]) (xs := answer a) calls after (.one arrives.step ids)
    { below := by rcases arrives.up with ⟨rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> rfl
      above := by
        rcases arrives.up with ⟨rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp [ipNativeRoutedAbove, untold, tookAbove, answer]
      up := by rw [List.flatMap_singleton]; exact came_up arrives
      down := by rcases arrives.up with ⟨rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> exact .nil }
    (by rw [IpLayerTop.latest_append, ← atSt.now_eq, latest_singleton_some _ _ _ (ipMovesTo_outside arrives.accepted), here,
      Nat.max_self, atSt.aged, here])
    (by rw [errorTimes4_append]; exact counted.trans (List.append_nil _).symm)
    (atSt.redirects_on calls fun _ => id)
    (fun plain => (atSt.defaultHops fun ev inside => plain ev (List.mem_append_left _ inside)).hops.left .of_q
      fun _ inside _ => inside)
    (atSt.control.covered
      (atSt.control.crossed.next (.arrives arrives.below) (fun _ took => mtu (by
        by_contra four
        obtain ⟨_, _, took⟩ := took
        have came := arrives.below.symm.trans took
        simp [arrivalOf, four] at came)) (fun _ => show Plain4 (ipEvolvedBelow c₀ (.normal ev)) from arrives.below ▸ arrives.plain)
        arrives.whole (sendsPlain_of_below arrives.below)) atSt.control.own.still
      (.snoc (log := []) (.nil rfl) arrives.judged))
    (atSt.passed.append (crosses_answer arrives.named))
  have tail := quiet.append (List.forall_mem_singleton.mpr
    (ipEvQuiet_of_preservesSix (apart := True) (e := .inHost now.val ev address) trivial arrives.accepted fun _ => trivial))
  have onTime := atSt.onTime record timed
  have here' : OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 l₀ l st now { s with host } (h ++ answer a) st.q
    (arrivedBy now.val ev) but := ⟨clock, rfl, _, record, tail, timed, onTime, rfl⟩
  obtain ⟨_, record, tail, on⟩ := here'.on
  refine ⟨arrives.routing, ?_, fun {x why} is back => ?_⟩
  · obtain ⟨q, owed, ended⟩ := record.at_clock tail (fun _ _ _ => arrivedBy_free) (congrArg _ clock).le
      (by rw [← clock]; exact record.inv.nowBelowMax)
    rw [show ({ host with now } : StackDifftest.StackHost im) = host by rw [← clock]] at ended
    have ⟨_, table, _, after, _⟩ := ended
    exact ⟨q, on ended, (·.still (record.same_self after table) owed), ⟨owedAway_same (record.same_self after table) owed, .inl owed⟩⟩
  · obtain ⟨is_, -⟩ | ⟨x', _, is_, -, read⟩ := arrives.up
    · cases is.symm.trans is_
    cases is.symm.trans is_
    rcases x with up | _
    swap
    · exact (read.elim id id).elim
    have paths := arrive_local_paths run (by rw [is]; nofun)
    have room := (ready.kept paths kept.1.clock (congrArg _ clock).le atSt.inv.owed record.inv.owed
      (UScalar.eq_of_val_eq (record.inv.ringFrozen.symm.trans atSt.inv.ringFrozen))).fits record.inv.owed
    obtain ⟨told, q, ran, handed, errs, home, -⟩ := record.back_inside tail within clock (record := up)
      (fun same => ⟨turned (by rw [is, same]), room, _, (arrives.handed (by rw [is, same])).1⟩)
      (fun _ _ _ => arrivedBy_free) aims back
    subst is
    exact ⟨told, q, ran, on (by simpa [answer] using handed), fun udp => errs fun is => udp (congrArg _ is), home⟩

/-- IP holds a route when the rules have one. -/
private theorem IpNativeUnifiedAt.has_routes (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) :
    st.tried4 ≠ [] ∨ st.tried6 ≠ [] → HasRoutes s := by
  rw [atSt.routes4Eq, atSt.routes6Eq, ← atSt.inv.routes4Take, ← atSt.inv.routes6Take]
  exact Or.rec .of_routes4 .of_routes6

/-- What is for the host itself is so at any time while the host holds no route. -/
theorem IpNativeUnifiedAt.self_at (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) {t t' : Nat}
    (settled : HasRoutes s → t = t') {address : List UInt8} (self : st.ToSelf c₀ t address) : st.ToSelf c₀ t' address := by
  unfold IpEvolvedState.ToSelf at self ⊢
  refine self.imp id (.imp id fun ⟨at_, clock, which⟩ => ⟨at_, clock.trans (settled (atSt.has_routes ?_)), which⟩)
  rcases which with ⟨own, -, takes, -⟩ | ⟨own, -, takes, -⟩
  · refine .inl fun none_ => ?_
    rw [st.takes4_no_routes none_] at takes
    cases takes
  · refine .inr fun none_ => ?_
    unfold IpEvolvedState.takes6 at takes
    rw [none_, selectRoute6_nil] at takes
    simp at takes

/-- When IP is ready for a turn at `now`, a call at `now` is at that time, and the rules are there already when they have a
route. -/
theorem IpNativeUnifiedAt.settles (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    (ready : IpEgressClockReadyAt now s) (within : callNow now = now) :
    st.clock now = now.val ∧ (st.tried4 ≠ [] ∨ st.tried6 ≠ [] → st.q.aged = now.val) := by
  have there : callTime now = now.val := (callNow_val now).symm.trans (congrArg _ within)
  exact ⟨by rw [IpEvolvedState.clock, within, atSt.aged]; exact Nat.max_eq_left (ready.ceiling.trans_eq there),
    fun routes => atSt.aged.trans ((ready.settled (atSt.has_routes routes)).trans there)⟩

#print axioms IpNativeUnifiedAt.arrives_inside

/-- IP wrote `packet` for the SEND `rq` of `octets` to the host itself, which left `host`, and took it in at once. Both are on the
record, and so is the call that takes the packet back when a transport hands it back. No neighbor of `st`, the state before,
changes. If the host owed itself only errors about UDP datagrams, that stays so when this is one, and what it owes that is not for
itself stays (`OwedInside`). -/
def CrossesInside (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (st : IpEvolvedState) (s : StackDriven.IpState im) (l₀ l : List IpNativeRoutedEv) (h : List IpEv) (now : U64)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8) (host : StackDifftest.StackHost im) (packet : Slice U8)
        (but : List UInt8 → Prop := fun _ => False) :
    Prop :=
  let sent := h ++ [.above (.unit rq octets)]
  ∃ es q was, q.six = st.q.six ∧ WentInside es now rq octets packet.val ∧ CameOn c₀ e4₀ g4 g6 six₀ l₀ l es now ∧ host.now = now ∧
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 { s with host } (l ++ es) sent { st with q } was but ∧
    ∃ a taken, Host.arrive_local (ipMem im) host now packet = ok (a, taken) ∧ IpLayerTop.routing taken = IpLayerTop.routing host ∧
      (∃ d, a = .Up (.Upward (.Transport rq.protocol d))) ∧
      (∃ q', OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 (l ++ es) (l ++ es) { st with q } now { s with host := taken }
        (sent ++ answer a) q' .none but ∧
        (rq.protocol.val = 17 → OnlyErrors c₀ st now.val → OnlyErrors c₀ { st with q := q' } now.val) ∧ OwedInside c₀ st { st with q := q' } now.val) ∧
      ∀ {x why}, a = .Up x → RfcFormIpReading.ipBackUp why x →
        ∃ told q', Host.refused_local (ipMem im) taken now why = ok told ∧
          OnRecordAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 (l ++ es) (l ++ es) { st with q } now { s with host := told }
            (sent ++ [.up (.record x), .above (.refusal why)]) q' .none but ∧
          (rq.protocol.val = 17 → OnlyErrors c₀ st now.val → OnlyErrors c₀ { st with q := q' } now.val) ∧ OwedInside c₀ st
            { st with q := q' } now.val

end StackGlue.Poll
