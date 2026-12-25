import StackProofs.Top.Accept.ArpShown
import StackProofs.Top.Accept.LearnsShown
import StackProofs.Top.Accept.FinalOpenSpaced
import StackProofs.Top.Accept.FinalReads
import StackProofs.Top.Accept.FinalRest
import StackProofs.Top.Accept.LateRest
import StackProofs.Top.Accept.RefusedCause
import StackProofs.Top.Accept.RefusedOwn
import StackProofs.Top.Accept.RunFrames
import StackProofs.Top.Accept.CarriedRun
import StackProofs.Top.Accept.AskedRun
import StackProofs.Top.Accept.ClockedOfStands
import StackProofs.Top.Accept.PollSaysCall
import StackProofs.Top.Accept.TcpClock
import StackProofs.Top.Accept.SettingsRefused
import StackProofs.Top.Accept.SettingsOnlyAsked
import StackProofs.Top.Accept.RoutesRefused
import StackProofs.Top.Accept.InForceCalls
import StackProofs.Top.Accept.NoAddresses
import StackProofs.Top.Accept.ReadsContext
import StackProofs.Top.Accept.ReadsSource
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Accept.TcpRulesOfCode
import StackProofs.Top.Accept.WakesForLaterCall
import StackProofs.Top.Accept.WakesForLink
import StackProofs.Top.Accept.FinalClock
import StackProofs.Top.Accept.CommitsAsked
import StackProofs.Top.Accept.LinkAsked
import StackProofs.Top.Accept.LinkGivenRecord
import StackProofs.Top.Accept.MessagesAnswered
import StackProofs.Top.Accept.SourcesShown
import StackProofs.Top.Accept.StationsOwes

/-! # The last join: `CallShows` for one call

What came on record in one call of a program is what the program, the device and the clock saw, from
what stands before the call. Proved fields: `frames`, `carried`, `link`, `ip`, `tcp`, `asked`, `clock`,
`tcpClock`, `cause`, `arp`, `sources`, `stale`, `messages`, `refusedOwn`, `settings`; `inForce` (from
`RecordsHold` after the call); `polled` but for the fields `late`, `now`, `spaced` and `spacedMessage` of `WakesFor`;
and `reads`.
Every other field is an open lemma of a FinalOpen file, so this
is NOT a proved clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

namespace CallRan

theorem settingsAsked (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    SettingsAsked s g r step (recordsSeen seen items) where
  groups := (onlyAsked c.low c.ran.shown items).groups
  joined :=
    joined c.stood.with_.reached
      (by rw [native_ip_mtu c.stood.with_.reached, ← c.stood.with_.holds.ip]; exact c.stood.settings.ipMtu)
      c.stood.settings.held.groups c.stood.settings.groups c.low c.ran.shown items
  commits := commits_asked c.stood.with_.reached c.saw c.ran.shown
  anyIp := (onlyAsked c.low c.ran.shown items).anyIp
  timeout := (onlyAsked c.low c.ran.shown items).timeout
  noTimeout := (refusedRight c.stood.with_.reached c.stood.with_.holds.medium call c.ran.shown).noTimeout
  addresses := c.stood.settings.addrs.shown c.stood.settings.addresses c.ran.shown
  noAddresses := c.noAddresses
  noRoutes := routesRefused call c.ran.shown
  station := (onlyAsked c.low c.ran.shown items).station
  noStation := (refusedRight c.stood.with_.reached c.stood.with_.holds.medium call c.ran.shown).noStation
  learned := (onlyAsked c.low c.ran.shown items).learned
  learns := c.learns
  link4 := link4_asked c.stood.with_.reached c.there c.ordered.valid.follows c.saw c.ran.shown
  link6 := link6_asked c.stood.with_.reached c.there c.ordered.valid.follows c.saw c.ran.shown
    (link_own6_in_record c.stood.with_.reached c.stood.with_.holds c.stood.starts c.stood.with_.records)
  broadcasts := broadcasts_asked c.stood.with_.reached c.there c.ordered.valid.follows c.saw c.ran.shown

theorem inForce (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (hold : RecordsHold codeOffsets s (r.and (recordsSeen seen items))) : InForce s (r.and (recordsSeen seen items)) step := by
  cases quiet : polls step.call with
  | true => exact c.inForce_of_poll_control quiet hold.control
  | false =>
    exact inForce_call c.stood.with_.reached c.there c.holds.link c.holds.ip c.starts.toStartsAtStation c.records call c.ran.shown
      quiet hold

theorem polled (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    PollSays codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g step :=
  have table := (c.stood.with_.reached.tcpTableKept c.stood.with_.table call).ready
  PollSays.of_arms c.pollSays c.wakeLink
    (.of_ip (WakeIpBoth.of_call call c.there table c.holds.ip c.records.ipLog c.ran.shown))
    (.of_tcp (WakeTcp.of_call codeOffsets call c.there table
      (by rw [tcpRules_code, c.holds.tcp, c.holds.tcpKey, c.holds.cookieKey, c.holds.mtu]) c.records.tcpLog c.ran.shown))
    c.wakeLate c.wakeNow (FinalOpen.wakeSpaced c) (FinalOpen.wakeSpacedMessage c) c.wakeLater

theorem reads (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (hold : RecordsHold codeOffsets s (r.and (recordsSeen seen items))) (what : Reading) (said : step.call = .reads what) :
    ReadsTrue codeOffsets s (r.and (recordsSeen seen items)) g step what := by
  have setting : SettingReadsTrue codeOffsets s g step := c.stood.settings.held.readsTrue c.ran.shown
  have context := contextReadsTrue codeOffsets (s := s) c.stood.with_.reached c.stood.with_.holds.medium
    c.stood.with_.holds.mtu
    call c.ran.shown
  have source := sourceReadTrue codeOffsets s c.stood.settings.addresses call c.ran.shown
  have stored := storedReadsTrue codeOffsets c.there c.holds.link c.holds.ip c.holds.medium c.starts.toStartsAtStation c.records call
    c.ran.shown
  cases what with
  | group v6 group joined => exact setting.group _ v6 group joined said
  | anyIp on => exact setting.anyIp _ on said
  | receiveLimit limit => exact setting.receiveLimit _ limit said
  | addresses list => exact setting.addresses _ list said
  | routes list => exact setting.routes _ list said
  | medium x => exact context _ g _ said
  | mtu x => exact context _ g _ said
  | broadcast remote answer => exact context _ g _ said
  | hardware answer => exact stored.hardware answer said hold g
  | reassemblyTimeout wait => exact stored.timeout wait said hold g
  | source remote answer =>
    cases answer with
    | some a => exact source _ g remote _ said
    | none => exact c.readsRest said rfl
  | _ => exact c.readsRest said rfl

theorem callShows (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (hold : RecordsHold codeOffsets s (r.and (recordsSeen seen items))) :
    CallShows codeOffsets s g r (recordsSeen seen items) step (CallRan.tcpNow g step) where
  frames := run_frames c.ordered c.stood.settings.held.limit c.ran items
  carried := run_carried c.stood.with_.reached c.ordered c.there c.stood.medium c.stood.settings.held.limit c.ran items
  link := c.linkOnClock
  ip := c.ipOnClock
  tcp := c.tcpOnClock
  asked := by
    have bound := StackAcceptJoin.asked c.stood.with_.reached c.ran
    rw [← c.stood.with_.holds.medium, ← c.stood.with_.holds.mtu] at bound
    exact bound
  cause := refused_cause c.stood.with_ c.stood.sizes c.stood.cause c.ran
  arp := arp_shown c.stood.with_.reached c.saw c.ordered c.there c.stood.medium c.stood.settings.held.limit c.ran items
  sources := by
    rw [c.stood.settings.held.anyIp, c.ran.shown.addressing_eq]
    exact sources_shown c.stood.with_.reached c.ordered.valid c.there c.low c.stood.ipHeld c.stood.with_.records.udpLog
      c.records.udpLog
  stale := c.stood.stale.not_sent c.stood.with_.reached c.ordered.valid c.saw
  messages := messages_answered c.ordered c.ran fun ip idle whole =>
    c.stood.messages.rested c.stood.with_.reached c.stood.with_.program c.stood.with_.holds c.stood.with_.table.ready
      c.stood.settings.held.given c.stood.with_.names ip idle whole
  stations := c.stationsRight
  refusedOwn := fun _ => run_refusedOwn c.stood.with_.reached c.ordered.valid c.there items
  clock := clocked_of_stands c.stood.with_.standsAt call c.ran.shown
  tcpClock := tcpClock g step
  settings := c.settingsAsked
  inForce := c.inForce hold
  polled := c.polled
  reads := c.reads hold

end CallRan

end StackAccept
