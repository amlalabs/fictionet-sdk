import TcpLayer.Lemmas.Handshake.Cookie.Host.EvOkKeyed
import TcpLayer.Lemmas.Handshake.Cookie.Host.Record
import TcpLayer.Lemmas.Handshake.Cookie.Host.Rules

/-!
# The host's reading after a record in LISTEN opens by several events

A record `nm` in LISTEN takes the events `xs` at once, at one time `t` (RFC
4987 §3.6: a cookie open logs the rebuilt <SYN>, the rebuilt <SYN,ACK>, the
<ACK> and the <ACK>'s reactions in one take). Its last log `inc` becomes
`opened inc p a (xs.map Tagged.ev)`: read at the pair `p` and agreement `a`
of the connection it opens, with the events appended.

`hostReads_append_listen`: the host still reads its events (`HostReads`, at
any cookie key), given the reading before, that the record's last log is in
LISTEN (no protocol event, only entries its LISTEN clauses allow, naming no
pair), that the events fit `p`, open nothing, close no TIME-WAIT hand-off and
come at `t`, that each meets the host's arrival rules after the events before
it (`EvOk`, read with the new logs), that no other record holds a TCB of `p`,
that the opened log has not ended and meets the connection's rules
(`Inc.Ok`), and that the whole log meets `CookieOpensOk`.

It is the several-event, any-key form of
`TcpLayerTopHandshakeListenSynTrace.hostReads_snoc_listen_syn` (one received
<SYN>, no key). The logs between the events are never read as records' logs:
only the whole extended log has to meet the endpoint rules.
-/

open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeHostLog (totalOwn incAt_append_left mem_conn_of_mem_subLog)
open TcpLayerTopHandshakeListenSynTrace (ListenEntryOk entry_before_last_listen)
open TcpLayerTopDataGeneralGoReadsAppend (subLog_map_conn names_map_conn)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieHost

variable {M : Type}

/-- **The host's reading after a record in LISTEN opens by several events.** -/
theorem hostReads_append_listen {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag} {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    {nm : Nat} {bound : conn.Bound} {p : Lookup.Pair AddressesRoutes.Address} {a : Agreed}
    {init : List (Inc M)} {inc : Inc M} {xs : List (Tagged M)} {t : Nat}
    (hmem : nm ∈ names log) (hcs : cs nm = init ++ [inc])
    -- The record's last log is in LISTEN.
    (hproto : inc.proto = [])
    (hno_addr : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none)
    (hent : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    (hpair_none : ∀ y ∈ (subLog nm log).drop ((subLog nm log).length - inc.own.length),
      y.pair = none)
    -- The events.
    (hxs : xs ≠ [])
    (htime : ∀ e ∈ log, ∀ ta, e.time = some ta → ta ≤ t)
    (hxt : ∀ x ∈ xs, x.ev.time = some t)
    (htag : ∀ x ∈ xs, TagOk p x)
    (hcall : ∀ x ∈ xs, x.ev.openCall = none)
    (hhandoff : ∀ x ∈ xs, ∀ u, x.ev ≠ .entry (.wire (.closed u .handOff)))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (huniq : ∀ nm', nm' ≠ nm → p ∉ (recordAt cs log nm').tcbs)
    (hev : ∀ j x, xs[j]? = some x →
      EvOk (cfgOf secret).host.mmsSAtOpen (Function.update cs nm (init ++ [opened inc p a (xs.map Tagged.ev)]))
        (log ++ (xs.take j).map (HostEv.conn nm)) (.conn nm x) (cfgOf secret).host.dropListenSynFin
        (cookies.map fun tag => ⟨tag, (cfgOf secret).host.mmsR, cfg.diffserv⟩))
    -- The opened log.
    (hlive : ended (opened inc p a (xs.map Tagged.ev)).proto = false)
    (hok : (opened inc p a (xs.map Tagged.ev)).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer (log ++ xs.map (HostEv.conn nm))
        (Function.update cs nm (init ++ [opened inc p a (xs.map Tagged.ev)])) nm
        (opened inc p a (xs.map Tagged.ev)))
      (hostHandedOff (log ++ xs.map (HostEv.conn nm))
        (Function.update cs nm (init ++ [opened inc p a (xs.map Tagged.ev)])) nm
        (opened inc p a (xs.map Tagged.ev))))
    (hcookie : CookieOpensOk cookies (log ++ xs.map (HostEv.conn nm))
      (Function.update cs nm (init ++ [opened inc p a (xs.map Tagged.ev)]))) :
    HostReads cfgOf secret tolPpm cfg (log ++ xs.map (HostEv.conn nm))
      (Function.update cs nm (init ++ [opened inc p a (xs.map Tagged.ev)])) cookies := by
  set c' := opened inc p a (xs.map Tagged.ev) with hc'
  set cs' := Function.update cs nm (init ++ [c']) with hcs'def
  have hcs' : cs' nm = init ++ [c'] := by simp [cs']
  have hother : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [cs', h]
  have reads := hreads
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hto_listen, hpw, oldHandoffs, -⟩ := hreads
  have hrec_nm := hrecs nm hmem
  rw [hcs] at hrec_nm
  have hflat : (subLog nm log).map Tagged.ev = ((init ++ [inc]).map fun c => c.own).flatten :=
    hrec_nm.ownEvents
  have htot : (subLog nm log).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hflat
    simpa [totalOwn] using hlen
  have hrec_pre : ∀ k n, recordAt cs' (log.take k) n = recordAt cs (log.take k) n :=
    fun k n => recordAt_opened_pre hcs hcs' hother hproto hent htot k n
  have hts_pre : ∀ k n, tsForNewAt cs' (log.take k) n = tsForNewAt cs (log.take k) n :=
    fun k n => tsForNewAt_opened_pre hcs hcs' hother htot k n
  have hEv_pre : ∀ k {e : HostEv M} {d : Bool} {ck : Option Cookie.Keyed},
      EvOk (cfgOf secret).host.mmsSAtOpen cs (log.take k) e d ck → EvOk (cfgOf secret).host.mmsSAtOpen cs' (log.take k) e d ck :=
    fun k => evOk_congr_keyed (fun n => (hrec_pre k n).symm) (fun n => (hts_pre k n).symm)
      (hardIcmp_opened_pre hcs hcs' hother hproto htot k)
      (kept_opened_pre hcs hcs' hother htot k)
  have donor : ∀ i n (tag : Tagged M) u, i + 1 < log.length → log[i]? = some (.conn n tag) →
      tag.ev = .entry (.wire (.closed u .handOff)) →
      (current (cs' n) (subLog n (log.take i)).length).map
          (fun q => (q.1.pair, q.1.agreed, entries q.2)) =
        (current (cs n) (subLog n (log.take i)).length).map
          (fun q => (q.1.pair, q.1.agreed, entries q.2)) :=
    fun i n tag u _ atTag closes => donor_opened_pre hcs hcs' hother hflat hent i n tag u atTag closes
  have prefixFrame : ∀ i < log.length, ∀ n ∈ names (log.take i),
      (recordAt cs' (log.take i) n).listening = (recordAt cs (log.take i) n).listening ∧
      tsForNewAt cs' (log.take i) n = tsForNewAt cs (log.take i) n :=
    fun i _ n _ => ⟨congrArg (·.listening) (hrec_pre i n), hts_pre i n⟩
  have ordinary : ∀ n (y : Tagged M) u, HostEv.conn n y ∈ xs.map (HostEv.conn nm) →
      y.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n y u member
    obtain ⟨x, hx, same⟩ := List.mem_map.mp member
    obtain ⟨-, rfl⟩ := HostEv.conn.inj same
    exact hhandoff x hx u
  have nextOk := recReads_extendLast_preserve_init (suf := xs.map (HostEv.conn nm)) hcs hcs'
    (by rw [hcs]; exact hflat) (hrecs nm hmem).incOk hok
    (fun i n y u _ old closed _ _ =>
      TcpLayerTopFrameToListen.handOffRecipient_in_prefix complete ordinary i n y u old closed)
    donor prefixFrame
  rw [hcs'] at nextOk
  -- The hand-off rule read with the new logs, then after the events.
  have frameHandoffs : HandOffsOk log cs' := by
    apply (show HandOffsOk (log ++ []) cs' → HandOffsOk log cs' by
      rw [List.append_nil]
      exact id)
    refine TcpLayerTopFrameToListen.handOffsOk_append_non_handoff (M := []) oldHandoffs
      (fun _ _ _ _ _ _ next => by simpa only [List.append_nil] using next)
      (fun _ _ _ gone => nomatch gone) ?_ (fun i _ => held_eq_of_recordAt (fun n _ => hrec_pre i n)) ?_
    · intro i n tag u previous history _ atTag closes oldCurrent
      have same := donor_opened_pre hcs hcs' hother hflat hent i n tag u atTag closes
      rw [oldCurrent] at same
      cases now : current (cs' n) (subLog n (log.take i)).length with
      | none => simp [now] at same
      | some reading =>
        obtain ⟨previous', history'⟩ := reading
        simp only [now, Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
        exact ⟨previous', history', rfl, same.1, same.2.1, same.2.2⟩
    · intro i n tag u recipient received r m previous history hasNext atTag closes oldCurrent atRx
        receives c readIss iss issued
      obtain ⟨earlier, earlierLog, reading, _, rest⟩ := oldHandoffs i n tag u atTag closes
      rw [oldCurrent] at reading
      obtain ⟨rfl, rfl⟩ := Option.some.inj reading
      obtain ⟨other, otherTag, _, _, _, otherRead, _, _, _, _, floor⟩ := rest hasNext
      obtain ⟨rfl, rfl⟩ := HostEv.conn.inj (Option.some.inj (atRx.symm.trans otherRead))
      apply floor c _ iss issued
      by_cases equal : recipient = nm
      · subst recipient
        have before := entry_before_last_listen hflat hent atRx receives id
        rw [hcs', incAt_append_left init [c'] before] at readIss
        rwa [hcs, incAt_append_left init [inc] before]
      · rwa [hother recipient equal] at readIss
  have handoffs := TcpLayerTopFrameToListen.handOffsOk_append_same frameHandoffs complete ordinary
    (fun _ _ => rfl) (fun _ _ => rfl)
  have keyed : ((cookies.map fun tag => (⟨tag, (cfgOf secret).host.mmsR, cfg.diffserv⟩ : Cookie.Keyed)).map
      Cookie.Keyed.tag) = cookies := by
    cases cookies <;> rfl
  refine ⟨?_, ?_, incHostOpenOk_opened hopen_ok hcs hcs' hother hproto htot hcall,
    unique_opened huniq_all hrec_pre hcs' hother htot
      (fun x hx => isOpen_false_of_openCall (hcall x hx)) huniq,
    active_opened hact_all hrec_pre hcs hcs' hother hflat hent hcall, ?_, ?_, handoffs,
    by rw [keyed]; exact hcookie⟩
  -- 1. RecReads of every record
  · intro n hn
    rw [TcpLayerTopHandshakeHostLog.names_append] at hn
    by_cases hne : n = nm
    · subst n
      rw [hcs', TcpLayerTopHandshakeHostLog.subLog_append, subLog_map_conn]
      simp only [↓reduceIte]
      exact recReads_opened hrec_nm hproto hno_addr hent hpair_none hxs
        (fun y hy ta hta => htime _ (mem_conn_of_mem_subLog hy) ta hta) hxt htag hlive nextOk
    · have named : n ∈ names log := by
        rcases List.mem_append.mp hn with old | added
        · exact old
        · rw [names_map_conn] at added
          obtain ⟨_, _, h⟩ := List.mem_map.mp added
          exact absurd h.symm hne
      exact TcpLayerTopFrameToListen.recReads_append_same (hrecs n named)
        (by rw [TcpLayerTopHandshakeHostLog.subLog_append, subLog_map_conn]; simp [Ne.symm hne])
        (hother n hne) donor prefixFrame
  -- 2. EvOk of every event
  · intro i e hi
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hEv_pre i (hev_all i e hi)
    · rw [List.getElem?_append_right (by omega), List.getElem?_map] at hi
      cases hj : xs[i - log.length]? with
      | none => rw [hj] at hi; cases hi
      | some x =>
        rw [hj] at hi
        simp only [Option.map_some, Option.some.injEq] at hi
        subst hi
        have htk : (log ++ xs.map (HostEv.conn nm)).take i =
            log ++ (xs.take (i - log.length)).map (HostEv.conn nm) := by
          rw [List.take_append, List.take_of_length_le (by omega), List.map_take]
        rw [htk]
        exact hev _ x hj
  -- 5. The return to LISTEN
  · refine TcpLayerTopFrameToListen.toListenOk_append_conns hto_listen xs hother ?_
    rw [hcs']
    exact TcpLayerTopFrameToListen.listenNext_snoc
      (TcpLayerTopFrameToListen.listenNext_of_last hto_listen hmem hcs) rfl
      (fun ended => absurd (hlive.symm.trans ended) Bool.false_ne_true)
  -- 6. Host-wide timestamps
  · rw [List.pairwise_append]
    refine ⟨hpw, ?_, ?_⟩
    · have hall_t : ∀ e ∈ xs.map (HostEv.conn nm), e.time = some t := by
        intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hxt x hx
      generalize xs.map (HostEv.conn nm) = ys at hall_t ⊢
      induction ys with
      | nil => exact List.Pairwise.nil
      | cons e tl ih =>
        refine List.Pairwise.cons ?_ (ih (fun y hy => hall_t y (List.mem_cons_of_mem _ hy)))
        intro b hb ta tb hta htb
        rw [hall_t e List.mem_cons_self] at hta; rw [hall_t b (List.mem_cons_of_mem _ hb)] at htb
        cases hta; cases htb; exact Nat.le_refl _
    · intro e he b hb ta tb hta htb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      change x.ev.time = some tb at htb
      rw [hxt x hx] at htb; cases htb
      exact htime e he ta hta

end TcpLayerCookieHost
