import TcpLayer.Lemmas.PeerFirstSyn
import TcpLayer.Lemmas.RowAsLog.UserCalls
import TcpLayer.Top.Calls.Relation

/-! # The host takes the first value of an option that a SYN has more than once

`reading_takes_first`: the log of the host has a reading in which every connection agreed on the first MSS (RFC 9293
3.7.1) and the first Window Scale (RFC 7323 2.2) of the peer's first SYN. RFC 9293 3.1 does not say which value counts
when a SYN has an option twice; `AgreedOk` allows each. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerRowAsLog

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv}
  {h : List LayerEvSettle}

/-- The invariant's reading: every connection log agreed on the first values. -/
theorem agreed_takes_first {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey)) (values : FirstValues cs l) {nm : Nat} (named : nm ∈ names (toHostLog l))
    {c : Inc Msg} (inside : c ∈ cs nm) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    {syn : Segment} {rest : List Segment} (syns : peerSyns c.proto = syn :: rest) :
    (syn.mssValues ≠ [] → c.agreed.sendMss = flooredMss (option syn.mssValues)) ∧
      (syn.wsValues ≠ [] → c.agreed.sndShift = effectiveShift (option syn.wsValues)) := by
  have taken : FirstOf c.agreed syn := by
    obtain ⟨_, _, valid⟩ := TcpLayerTopFrameSends.events_of_reads reads named inside
    cases seen : peerSyn c.proto with
    | none =>
      have none_ : peerSyns c.proto = [] := by
        rw [TcpLayerOldSyn.peerSyns_eq, TcpLayerPeerFirstSyn.firstSynAck_none seen,
          TcpLayerPeerFirstSyn.no_initial_of_none seen]
        rfl
      exact nomatch none_.symm.trans syns
    | some r =>
      have head := TcpLayerPeerFirstSyn.peerSyns_head valid seen
      rw [syns] at head
      cases head
      exact values nm named c inside r seen
  constructor
  · intro some_
    obtain ⟨v, vs, is⟩ := List.exists_cons_of_ne_nil some_
    rw [is, first]; exact taken.1 v (by rw [is]; rfl)
  · intro some_
    obtain ⟨v, vs, is⟩ := List.exists_cons_of_ne_nil some_
    rw [is, first]; exact taken.2.1 v (by rw [is]; rfl)

/-- `reading_takes_first` of the reading of the invariant. -/
theorem takes_first {cs : Nat → List (Inc Msg)}
    (own : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (project l))
      cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws (config.after l) key cookieKey deviceMtu s cs (project l))
    (option : List Nat → Nat) (first : ∀ v vs, option (v :: vs) = v) :
    ∀ nm ∈ names (toHostLog (project l)), ∀ c log,
      current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log) →
      ∀ syn rest, peerSyns (proj (entries log)) = syn :: rest →
        (syn.mssValues ≠ [] → c.agreed.sendMss = flooredMss (option syn.mssValues)) ∧
        (syn.wsValues ≠ [] → c.agreed.sndShift = effectiveShift (option syn.wsValues)) := by
  intro nm named c log now syn rest syns
  obtain ⟨inside, rfl⟩ := current_is_last (own.1 nm named) now
  exact agreed_takes_first own rows.rows.first_values named inside first syns

/-- For `option` a function that gives the first of the values. `now` is any connection of the reading that a name has
now, an ended one too. -/
theorem reading_takes_first (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (option : List Nat → Nat) (first : ∀ v vs, option (v :: vs) = v) :
    ∃ cs, HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (project l))
        cs (tcpCookieTags cookieKey) ∧
      ∀ nm ∈ names (toHostLog (project l)), ∀ c log,
        current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log) →
        ∀ syn rest, peerSyns (proj (entries log)) = syn :: rest →
          (syn.mssValues ≠ [] → c.agreed.sendMss = flooredMss (option syn.mssValues)) ∧
          (syn.wsValues ≠ [] → c.agreed.sndShift = effectiveShift (option syn.wsValues)) := by
  obtain ⟨-, _, base, -, -⟩ := rel
  obtain ⟨cs, own, rows, -⟩ := base.witness
  exact ⟨cs, own, takes_first own rows option first⟩

end TcpTop
