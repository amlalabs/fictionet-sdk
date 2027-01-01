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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # No source routes in any connection log (`TcpLayerTopRouteFree`)

The TCP layer takes no IP options. Its reading builds every arrival with no
return route and every active OPEN with no route (`tcpReading`). A layer run
logs, in the call log `l`, exactly what its inputs read as (`Kept.below`,
`Kept.above`), and every received entry and every OPEN call of a record's
connection logs is one of those inputs. So no connection log of the host
saves a return route (RFC 9293 §3.9.2.1) or carries a route given to an
active OPEN: `routeFree_of_kept`. The option-size term of `smssCap`
(`routeOptionFloor`) is then zero on every log the layer produces.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRfc

set_option autoImplicit false

namespace TcpLayerTopRouteFree

/-- An entry that carries no source route: a received segment without a
return route, an active OPEN without a route. -/
def RouteFreeEntry (e : Entry Msg) : Prop :=
  (∀ x m, e = .received x m → x.arrival.returnRoute = none) ∧
  (∀ t la rb r, e = .user t (.openActive la rb r) → la.isSome = true ∧ r = none)

/-! ## What the reading reads -/

/-- The TCP reading's arrivals carry no return route and no IP options. -/
theorem tcpReading_segment_routeFree {d : List (Item (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
      (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))))}
    {b : Took (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_datagrams.SendRefusal}
    {src dst : AddressesRoutes.Address} {s : SegmentIn}
    (h : tcpReading.below d b = .host (.segment src dst s)) :
    s.facts.returnRoute = none ∧ s.ip.ipOptions = [] := by
  simp only [tcpReading] at h
  split at h <;> first
    | (rename_i f; cases f <;> simp [tcpRefusalOf, IpRefusal.below] at h; done)
    | (cases h; done)
    | (cases h; exact ⟨rfl, rfl⟩)

/-- A lower input outside the notification readings must have crossed as a
record or a refusal. -/
theorem mem_tookBelow {B U W D Bl Ab Rq Ur Rd Rf Q A N : Type}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} (y : B)
    (nr : ∀ t, y ∉ (rd.deferred t).toList)
    (nf : ∀ t, y ∉ (rd.failed t).toList)
    (nw : ∀ t, y ∉ (rd.waiting t).toList) :
    ∀ (h done : List (Ev Bl Ab Rq Ur Rd Rf Q A N)), y ∈ tookBelow rd done h →
      ∃ d b, y = rd.below d b
  | [], _, hy => by simp [tookBelow] at hy
  | e :: es, done, hy => by
    simp only [tookBelow, List.mem_append] at hy
    rcases hy with hy | hy
    · cases e with
      | below _ | unsent _ => exact ⟨_, _, List.mem_singleton.mp hy⟩
      | deferred t => exact (nr t hy).elim
      | failed t => exact (nf t hy).elim
      | waiting t => exact (nw t hy).elim
      | _ => cases hy
    · exact mem_tookBelow y nr nf nw es (done ++ [e]) hy

/-- Every input from above of a run is the reading of one that crossed, or the
reading's release. -/
theorem mem_tookAbove {B U W D Bl Ab Rq Ur Rd Rf Q A N : Type}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} :
    ∀ (h done : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (y : W), y ∈ tookAbove rd done h →
      (∃ d w, .above w ∈ h ∧ y = rd.above d w) ∨ y ∈ rd.released.toList
  | [], _, _, hy => by simp [tookAbove] at hy
  | e :: es, done, y, hy => by
    simp only [tookAbove, List.mem_append] at hy
    rcases hy with hy | hy
    · cases e <;> simp at hy
      · exact Or.inl ⟨_, _, List.mem_cons_self .., hy⟩
      · exact Or.inr (by simpa using hy)
    · exact (mem_tookAbove es (done ++ [e]) y hy).imp_left fun ⟨d, w, crossed, reads⟩ =>
        ⟨d, w, List.mem_cons_of_mem _ crossed, reads⟩

/-- The reading's OPEN calls give an active OPEN a local address and no route. -/
theorem tcpReading_above_openActive {d : List (Told (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
      (fictionet_interface_streams.tcp.TcpHostAnswer × List U8) fictionet_interface_datagrams.SendRefusal)}
    {w : Asked fictionet_core.layer.NoUnit fictionet_interface_streams.tcp.TcpError
      (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)}
    {la : Option AddressesRoutes.Address} {rb : Bool} {r : Option (List Nat)}
    (h : (∃ o, tcpReading.above d w = .opens o (.openActive la rb r)) ∨
      ∃ nm, tcpReading.above d w = .call nm (.openActive la rb r)) :
    la.isSome = true ∧ r = none := by
  rcases h with ⟨o, h⟩ | ⟨nm, h⟩ <;>
  · simp only [tcpReading] at h
    split at h
    · rename_i rq _; exact nomatch rq
    · rename_i rq; exact nomatch rq
    · split at h <;> first
        | (cases h; exact ⟨rfl, rfl⟩)
        | (cases h)
        | (simp only [tcpSettingAsk] at h; split at h <;> (try split at h) <;> cases h)
    · cases h

/-! ## The host log's inputs -/

private theorem toHostLog_cons (e : CallsEv Msg) (rest : List (CallsEv Msg)) :
    toHostLog (e :: rest) = toHostLog [e] ++ toHostLog rest := by
  rw [← toHostLog_append]; rfl

private theorem received_below_one {e : CallsEv Msg} {nm : Nat} {x0 : Tagged Msg} {x : Rx}
    {m : RecvMore} {p} (hmem : HostEv.conn nm x0 ∈ toHostLog [e])
    (hev : x0.ev = .entry (.received x m)) (hpair : x0.pair = some p) :
    ∃ src dst, CallsBelow.host (.segment src dst (x.input m)) ∈ CallsEv.below e := by
  cases e <;>
    aesop (add norm simp [toHostLog, CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below,
      hostBelowToCalls])

/-- A received entry of a record's connection log in the host log was read
from below by the run. -/
theorem received_below {l : List (CallsEv Msg)} {nm : Nat} {x0 : Tagged Msg} {x : Rx}
    {m : RecvMore} {p}
    (hmem : HostEv.conn nm x0 ∈ toHostLog l) (hev : x0.ev = .entry (.received x m))
    (hpair : x0.pair = some p) :
    ∃ src dst, CallsBelow.host (.segment src dst (x.input m)) ∈ l.flatMap CallsEv.below := by
  induction l with
  | nil => simp [toHostLog] at hmem
  | cons e rest ih =>
    rw [toHostLog_cons, List.mem_append] at hmem
    rw [List.flatMap_cons]
    rcases hmem with hmem | hmem
    · obtain ⟨src, dst, hb⟩ := received_below_one hmem hev hpair
      exact ⟨src, dst, List.mem_append_left _ hb⟩
    · obtain ⟨src, dst, hb⟩ := ih hmem
      exact ⟨src, dst, List.mem_append_right _ hb⟩

private theorem openActive_above_one {e : CallsEv Msg} {nm : Nat} {x0 : Tagged Msg} {t : Nat}
    {la : Option AddressesRoutes.Address} {rb : Bool} {r : Option (List Nat)}
    (hmem : HostEv.conn nm x0 ∈ toHostLog [e]) (hev : x0.ev = .entry (.user t (.openActive la rb r))) :
    (∃ o, Above.opens o (.openActive la rb r) ∈ CallsEv.above e) ∨
      ∃ n, Above.call n (.openActive la rb r) ∈ CallsEv.above e := by
  cases e <;> simp only [toHostLog, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  case host hev0 =>
    subst hmem
    cases ho : x0.opens with
    | some o =>
      exact Or.inl ⟨o, by
        simp [CallsEv.above, HostEv.above, Tagged.above, hev, ho, TcpProtoSpec.Ev.above, UserCall.toAsk]⟩
    | none =>
      exact Or.inr ⟨nm, by
        simp [CallsEv.above, HostEv.above, Tagged.above, hev, ho, TcpProtoSpec.Ev.above, UserCall.toAsk]⟩
  all_goals aesop

/-- An active OPEN of a record's connection log in the host log was read
from above by the run. -/
theorem openActive_above {l : List (CallsEv Msg)} {nm : Nat} {x0 : Tagged Msg} {t : Nat}
    {la : Option AddressesRoutes.Address} {rb : Bool} {r : Option (List Nat)}
    (hmem : HostEv.conn nm x0 ∈ toHostLog l) (hev : x0.ev = .entry (.user t (.openActive la rb r))) :
    (∃ o, Above.opens o (.openActive la rb r) ∈ l.flatMap CallsEv.above) ∨
      ∃ n, Above.call n (.openActive la rb r) ∈ l.flatMap CallsEv.above := by
  induction l with
  | nil => simp [toHostLog] at hmem
  | cons e rest ih =>
    rw [toHostLog_cons, List.mem_append] at hmem
    rw [List.flatMap_cons]
    rcases hmem with hmem | hmem
    · rcases openActive_above_one hmem hev with ⟨o, ho⟩ | ⟨n, hn⟩
      · exact Or.inl ⟨o, List.mem_append_left _ ho⟩
      · exact Or.inr ⟨n, List.mem_append_left _ hn⟩
    · rcases ih hmem with ⟨o, ho⟩ | ⟨n, hn⟩
      · exact Or.inl ⟨o, List.mem_append_right _ ho⟩
      · exact Or.inr ⟨n, List.mem_append_right _ hn⟩

/-- Every event of a record's connection logs is route free when the run
read every input through the TCP reading. -/
theorem tagged_routeFree {l : List (CallsEv Msg)} {h : List LayerEv}
    (below : l.flatMap CallsEv.below = tookBelow tcpReading [] h)
    (above : l.flatMap CallsEv.above = tookAbove tcpReading [] h)
    {nm : Nat} {x0 : Tagged Msg} (hmem : HostEv.conn nm x0 ∈ toHostLog l)
    (htag : x0.ev.addressed = true → ∃ p, x0.pair = some p)
    (notRebuilt : ∀ en, x0.ev ≠ .rebuilt en) :
    ∀ e ∈ entries [x0.ev], RouteFreeEntry e := by
  intro e he
  refine ⟨fun x m hx => ?_, fun t la rb r hu => ?_⟩
  · cases hev : x0.ev with
    | entry en =>
      rw [hev] at he
      simp only [entries, List.mem_singleton] at he
      subst he; subst hx
      obtain ⟨p, hp⟩ := htag (by rw [hev]; rfl)
      obtain ⟨src, dst, hb⟩ := received_below hmem hev hp
      rw [below] at hb
      obtain ⟨d, b, hread⟩ := mem_tookBelow _
        (by intro; simp [tcpReading]) (by intro; simp [tcpReading]) (by intro; simp [tcpReading]) h [] hb
      exact (tcpReading_segment_routeFree hread.symm).1
    | dropped => rw [hev] at he; simp [entries] at he
    | reset t0 s er =>
      rw [hev] at he
      simp only [entries, List.mem_singleton] at he
      subst he; cases hx
    | rebuilt en => exact absurd hev (notRebuilt en)
  · cases hev : x0.ev with
    | entry en =>
      rw [hev] at he
      simp only [entries, List.mem_singleton] at he
      subst he; subst hu
      rcases openActive_above hmem hev with ⟨o, ho⟩ | ⟨n, hn⟩
      · rw [above] at ho
        rcases mem_tookAbove h [] _ ho with ⟨d, w, -, hread⟩ | hrel
        · exact tcpReading_above_openActive (Or.inl ⟨o, hread.symm⟩)
        · simp [tcpReading] at hrel
      · rw [above] at hn
        rcases mem_tookAbove h [] _ hn with ⟨d, w, -, hread⟩ | hrel
        · exact tcpReading_above_openActive (Or.inr ⟨n, hread.symm⟩)
        · simp [tcpReading] at hrel
    | dropped => rw [hev] at he; simp [entries] at he
    | reset t0 s er =>
      rw [hev] at he
      simp only [entries, List.mem_singleton] at he
      subst he; cases hu
    | rebuilt en => exact absurd hev (notRebuilt en)

/-- **Rebuilt entries too.** A rebuilt <SYN> arrives as the cookie <ACK> after it did
(`CookieOpensOk`), and that <ACK> is an input the reading read; a rebuilt <SYN,ACK> is no
arrival and no OPEN. So every event of a record is route free, with or without a cookie tag. -/
theorem tagged_routeFree_keyed {l : List (CallsEv Msg)} {h : List LayerEv}
    (below : l.flatMap CallsEv.below = tookBelow tcpReading [] h)
    (above : l.flatMap CallsEv.above = tookAbove tcpReading [] h)
    {tag : Option Cookie.Tag} {cs : Nat → List (Inc Msg)}
    (opens : CookieOpensOk tag (toHostLog l) cs)
    {nm : Nat} {x0 : Tagged Msg} (hmem : HostEv.conn nm x0 ∈ toHostLog l)
    (htag : x0.ev.addressed = true → ∃ p, x0.pair = some p) :
    ∀ e ∈ entries [x0.ev], RouteFreeEntry e := by
  cases hev : x0.ev with
  | rebuilt en =>
    intro e he
    simp only [entries, List.mem_singleton] at he
    subst he
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
    rcases opens.2 k nm x0 e hk hev with ⟨r, m, rfl⟩ | ⟨s, sm, rfl, -⟩
    · obtain ⟨p, tag', net, s, sm, y, my, pm, irs, lm, l', -, -, -, -, hack, -, -, -, -, -, -, -, -, -, -,
          harr, -⟩ := opens.1 k nm x0 r m hk hev
      have ackMem : HostEv.conn nm ⟨some p, none, .entry (.received y my)⟩ ∈ toHostLog l :=
        List.mem_of_getElem? hack
      have ackFree := tagged_routeFree below above ackMem (fun _ => ⟨p, rfl⟩)
        (fun en' h' => by cases h') (.received y my) (by simp [entries])
      refine ⟨fun x m' hx => ?_, fun t la rb r' hu => by cases hu⟩
      cases hx
      rw [harr]
      exact ackFree.1 y my rfl
    · exact ⟨fun x m hx => (by cases hx), fun t la rb r hu => (by cases hu)⟩
  | _ =>
    rw [← hev]
    exact tagged_routeFree below above hmem htag (fun en' h' => by rw [hev] at h'; cases h')

/-! ## Across a record's connection logs -/

private theorem entries_of_each {evs : List (Ev Msg)}
    (h : ∀ ev ∈ evs, ∀ e ∈ entries [ev], RouteFreeEntry e) :
    ∀ e ∈ entries evs, RouteFreeEntry e := by
  induction evs with
  | nil => intro e he; simp [entries] at he
  | cons ev evs ih =>
    intro e he
    have hrest := ih (fun ev' hev' => h ev' (List.mem_cons_of_mem _ hev'))
    cases ev with
    | entry en =>
      simp only [entries, List.mem_cons] at he
      rcases he with rfl | he
      · exact h _ List.mem_cons_self _ (by simp [entries])
      · exact hrest e he
    | dropped => exact hrest e he
    | reset t s er =>
      simp only [entries, List.mem_cons] at he
      rcases he with rfl | he
      · exact h _ List.mem_cons_self _ (by simp [entries])
      · exact hrest e he
    | rebuilt en =>
      simp only [entries, List.mem_cons] at he
      rcases he with rfl | he
      · exact h _ List.mem_cons_self _ (by simp [entries])
      · exact hrest e he

private theorem entries_single_sub {ev : Ev Msg} :
    ∀ {ys : List (Ev Msg)}, ev ∈ ys → ∀ e ∈ entries [ev], e ∈ entries ys
  | [], h => by cases h
  | y :: ys, h => by
    intro e he
    rcases List.mem_cons.mp h with rfl | h'
    · cases ev <;> simp [entries] at he ⊢ <;> simp [he]
    · have := entries_single_sub h' e he
      cases y <;> simp [entries] at this ⊢ <;> simp [this]

private theorem entries_sub {xs ys : List (Ev Msg)} (hxy : ∀ e ∈ xs, e ∈ ys)
    (hys : ∀ z ∈ entries ys, RouteFreeEntry z) : ∀ z ∈ entries xs, RouteFreeEntry z :=
  entries_of_each (fun ev hev e he => hys e (entries_single_sub (hxy ev hev) e he))

private theorem proj_received_entry {tr : List (Entry Msg)} {x : Rx} (shape : ShapeOk tr)
    (h : Event.received x ∈ proj tr) : ∃ m, Entry.received x m ∈ tr := by
  obtain ⟨y, hy, hev⟩ := List.mem_filterMap.mp h
  cases y with
  | received x' m =>
    simp only [Entry.event?, Option.some.injEq, Event.received.injEq] at hev
    subst hev; exact ⟨m, hy⟩
  | user _ uc => cases uc <;> simp [Entry.event?] at hev
  | wire w =>
    simp only [Entry.event?, Option.some.injEq] at hev
    subst hev
    exact (shape _ hy).elim
  | _ => simp [Entry.event?] at hev

private theorem linked_routeFree {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {offers : Inc Msg → Nat → List (Option Bool)}
    {handed : Inc Msg → Bool} :
    ∀ (cs : List (Inc Msg)) (b : Option (Inc Msg)),
      Linked (b.map Inc.toConn) (cs.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm cs →
      (∀ c ∈ cs, c.Ok cfgOf secret tolPpm cfg (offers c) (handed c)) →
      (∀ c ∈ cs, ∀ y ∈ entries c.own, RouteFreeEntry y) →
      (∀ c0 r, cs = c0 :: r → ∀ y ∈ entries c0.carried, RouteFreeEntry y) →
      ∀ c ∈ cs, ∀ y ∈ entries c.log, RouteFreeEntry y := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _ _ _ _ hc; cases hc
  | cons c rest ih =>
    intro b hlink hreop hok hown hcar
    have hc_log : ∀ y ∈ entries c.log, RouteFreeEntry y := by
      intro y hy
      unfold Conn.log at hy
      rw [entries_append, List.mem_append] at hy
      rcases hy with h1 | h2
      · exact hcar c rest rfl y h1
      · exact hown c List.mem_cons_self y h2
    intro targ htarg
    rcases List.mem_cons.mp htarg with rfl | hr
    · exact hc_log
    · cases rest with
      | nil => cases hr
      | cons d rest' =>
        refine ih (some c) hlink.2 hreop.2
          (fun x hx => hok x (List.mem_cons_of_mem _ hx))
          (fun x hx => hown x (List.mem_cons_of_mem _ hx))
          ?_ targ hr
        intro c0 r0 heq y hy
        cases heq
        have hfol := hlink.1.2.2
        cases hds : d.start with
        | fresh => rw [hds] at hfol; rw [hfol] at hy; cases hy
        | listen =>
          rw [hds] at hfol; rw [hfol] at hy
          exact hc_log y (Uniq.mem_entries_listenCarried hy)
        | reopened =>
          rw [hds] at hfol
          obtain ⟨x0, y0, m0, hgl, _, hcar_d⟩ := hfol
          rw [hcar_d] at hy
          rw [reopenCarried, entries_append, List.mem_append] at hy
          rcases hy with hy | hy
          · exact entries_sub (fun _ h => (List.mem_filter.mp h).1) hc_log y hy
          simp only [entries, List.mem_singleton] at hy
          subst hy
          obtain ⟨net, hnet, -, trace⟩ := hok c List.mem_cons_self
          have hro := hreop.1 hds net hnet
          obtain ⟨x1, y1, tail1, hglp, _, hop, _, _, harr⟩ := hro.2.2.1
          have hy1 : y0 = y1 := by
            have hp : d.proto = .received y0 :: proj (entries d.own) := by
              unfold Conn.proto Conn.log
              rw [hcar_d, entries_append, Uniq.proj_append, reopenCarried_proj]
              rfl
            rw [hp] at hop; cases hop; rfl
          subst hy1
          have hx_mem : Event.received x1 ∈ c.proto := List.mem_of_getLast? hglp
          obtain ⟨m1, hm1⟩ := proj_received_entry trace.1 hx_mem
          have hfree := (hc_log _ hm1).1 x1 m1 rfl
          refine ⟨fun x m hx => ?_, fun t la rb r hu => by cases hu⟩
          cases hx
          rw [harr]; exact hfree
        | resumed =>
          rw [hds] at hfol
          exact False.elim hfol

/-- A log of route-free entries saves no return route and gives an active
OPEN no route. -/
theorem routes_of_routeFree {tr : List (Entry Msg)} (h : ∀ e ∈ tr, RouteFreeEntry e) :
    returnRoutes tr = [] ∧ userRoute tr = none := by
  constructor
  · apply List.filterMap_eq_nil_iff.mpr
    intro e he
    cases e with
    | received x m =>
      have hroute := (h _ he).1 x m rfl
      dsimp only
      split <;> simp [hroute]
    | _ => simp
  · have key : ∀ v, lastCall tr (fun | .openActive _ _ r => some r | _ => none) = some v →
        v = none := by
      intro v hv
      unfold lastCall at hv
      obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? hv)
      have he' : e ∈ tr := List.mem_reverse.mp he
      cases e with
      | user t uc =>
        cases uc <;> simp at hfe
        subst hfe
        exact ((h _ he').2 _ _ _ _ rfl).2
      | _ => simp at hfe
    unfold userRoute
    cases hl : lastCall tr (fun | .openActive _ _ r => some r | _ => none) with
    | none => rfl
    | some v => simp [key v hl]

/-- For a run that read its inputs through the TCP reading (`Kept.below`,
`Kept.above`), every entry of every connection log of every record is route
free (`RouteFreeEntry`). -/
theorem routeFreeEntries_of_kept {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {cookies : Option Cookie.Tag}
    (below : l.flatMap CallsEv.below = tookBelow tcpReading [] h)
    (above : l.flatMap CallsEv.above = tookAbove tcpReading [] h)
    (hreads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies) {nm : Nat}
    (hnm : nm ∈ names (toHostLog l)) :
    ∀ c ∈ cs nm, ∀ y ∈ entries c.log, RouteFreeEntry y := by
  obtain ⟨⟨c0, rest, hcs, _, hcar0⟩, hlink, _, hreop, _, hflat, _, htag, hok⟩ := hreads.1 nm hnm
  have hown : ∀ c ∈ cs nm, ∀ y ∈ entries c.own, RouteFreeEntry y := by
    intro c hc
    apply entries_of_each
    intro ev hev
    have hmem : ev ∈ ((cs nm).map fun d => d.own).flatten :=
      List.mem_flatten.mpr ⟨c.own, List.mem_map.mpr ⟨c, hc, rfl⟩, hev⟩
    rw [← hflat] at hmem
    obtain ⟨x0, hx0, hx0ev⟩ := List.mem_map.mp hmem
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hx0
    obtain ⟨d, _, hok_tag⟩ := htag k x0 hk
    rw [← hx0ev]
    exact tagged_routeFree_keyed below above hreads.2.cookieOpensOk
      (TcpLayerTopRecoverable.mem_subLog hx0) (fun haddr => ⟨d.pair, hok_tag.2.1 haddr⟩)
  refine linked_routeFree (cfgOf := ownConfig cfgOf nm) (secret := secret) (tolPpm := tolPpm) (cfg := cfg)
    (cs nm) none hlink hreop hok hown ?_
  intro c' r' heq
  rw [hcs] at heq
  cases heq
  rw [hcar0]
  intro _ h
  cases h

/-- **No connection log of the host carries a source route.** For a run that
read its inputs through the TCP reading (`Kept.below`, `Kept.above`), every
connection log of every record saves no return route and gives an active
OPEN no route. -/
theorem routeFree_of_kept {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {cookies : Option Cookie.Tag}
    (below : l.flatMap CallsEv.below = tookBelow tcpReading [] h)
    (above : l.flatMap CallsEv.above = tookAbove tcpReading [] h)
    (hreads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies) {nm : Nat}
    (hnm : nm ∈ names (toHostLog l)) :
    ∀ c ∈ cs nm, returnRoutes (entries c.log) = [] ∧ userRoute (entries c.log) = none := by
  intro c hc
  exact routes_of_routeFree (routeFreeEntries_of_kept below above hreads hnm c hc)

/-- **No connection log of the host has a wildcard active OPEN.** Every active
OPEN the TCP reading reads names a local address. -/
theorem noWildOpen_of_kept {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {cookies : Option Cookie.Tag}
    (below : l.flatMap CallsEv.below = tookBelow tcpReading [] h)
    (above : l.flatMap CallsEv.above = tookAbove tcpReading [] h)
    (hreads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies) {nm : Nat}
    (hnm : nm ∈ names (toHostLog l)) :
    ∀ c ∈ cs nm, ∀ t b r, Entry.user t (.openActive none b r) ∉ entries c.log := by
  intro c hc t b r hm
  have hsome := ((routeFreeEntries_of_kept below above hreads hnm c hc _ hm).2 t none b r rfl).1
  cases hsome

#print axioms tagged_routeFree_keyed
#print axioms routes_of_routeFree
#print axioms routeFreeEntries_of_kept
#print axioms routeFree_of_kept
#print axioms noWildOpen_of_kept

end TcpLayerTopRouteFree
