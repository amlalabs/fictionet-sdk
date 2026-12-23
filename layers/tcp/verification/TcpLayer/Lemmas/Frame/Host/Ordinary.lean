import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Cookie.Tag

/-! # A slot step's events hold no hand-off close, read from the record's protocol log

`TcpLayerTopFrameHostRows.rowsInv_after` asks that the events of a `SlotStep`
hold no TIME-WAIT hand-off close (`ordinary`). A step that knows only what its
record's protocol log gained reads it here:

* `own_append`: the record's new last log is the old one with the step's own
  events appended (from the host readings before and after the step);
* `ordinary_of_proto_append`: when the protocol log gained `added` and `added`
  holds no hand-off close, no event of the step is a hand-off close;
* `oneWay_of_proto_append`: the step goes one way when `added` does.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopFrameHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l evs : List (CallsEv Msg)}
  {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc2 : Inc Msg}

/-- The record's new last log is the old one with the step's own events appended. -/
theorem own_append
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey)) :
    inc2.own = inc.own ++ (subLog (slotRecordId at_ row) (toHostLog evs)).map Tagged.ev := by
  have hread := hR.1 _ H.match0.in_names
  have hgrown := hR'.1 _ ((names_after H _).mpr H.match0.in_names)
  have appended := hgrown.ownEvents
  rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append, List.map_append,
    hread.ownEvents, H.cs_nm, H.cs'_nm] at appended
  simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] at appended
  exact List.append_cancel_left appended.symm

/-- The record's protocol log gains what the step's own events add. -/
theorem proto_append
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey)) :
    inc2.proto = inc.proto ++
      proj (entries ((subLog (slotRecordId at_ row) (toHostLog evs)).map Tagged.ev)) := by
  change proj (entries (inc2.carried ++ inc2.own)) = proj (entries (inc.carried ++ inc.own)) ++ _
  rw [H.carried_eq, own_append H hR hR', ← List.append_assoc, Uniq.entries_append, Uniq.proj_append]

private theorem entry_mem_entries {Message : Type} {e : Entry Message} :
    ∀ {es : List (Ev Message)}, Ev.entry e ∈ es → e ∈ entries es
  | [], h => by cases h
  | x :: es, h => by
    rcases List.mem_cons.1 h with rfl | rest
    · simp [entries]
    · cases x with
      | entry y => simp only [entries]; exact List.mem_cons_of_mem _ (entry_mem_entries rest)
      | dropped _ _ _ => simp only [entries]; exact entry_mem_entries rest
      | reset _ _ _ => simp only [entries]; exact List.mem_cons_of_mem _ (entry_mem_entries rest)
      | rebuilt _ => simp only [entries]; exact List.mem_cons_of_mem _ (entry_mem_entries rest)

/-- The step's events hold no hand-off close when the protocol log gained none. -/
theorem ordinary_of_proto_append
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey))
    {added : List Event} (grown : inc2.proto = inc.proto ++ added)
    (safe : ∀ u, Event.closed u .handOff ∉ added) :
    ∀ n x t, HostEv.conn n x ∈ toHostLog evs → x.ev ≠ .entry (.wire (.closed t .handOff)) := by
  intro n x t member closes
  obtain ⟨tag, same, _, _⟩ := H.quiet _ member
  obtain ⟨rfl, rfl⟩ := HostEv.conn.inj same
  have inTail : Ev.entry (.wire (.closed t .handOff)) ∈
      (subLog (slotRecordId at_ row) (toHostLog evs)).map Tagged.ev :=
    closes ▸ List.mem_map_of_mem (TcpLayerTopRecoverable.subLog_of_mem member)
  have projected : Event.closed t .handOff ∈
      proj (entries ((subLog (slotRecordId at_ row) (toHostLog evs)).map Tagged.ev)) :=
    List.mem_filterMap.mpr ⟨_, entry_mem_entries inTail, rfl⟩
  rw [List.append_cancel_left ((proto_append H hR hR').symm.trans grown)] at projected
  exact safe t projected

/-- The step goes one way when what the protocol log gained does. -/
theorem oneWay_of_proto_append
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey))
    {added : List Event} (grown : inc2.proto = inc.proto ++ added)
    (way : OneWay added := by first | exact Or.inl rfl | exact Or.inr rfl) :
    HostOneWay (toHostLog evs) := by
  have same := List.append_cancel_left ((proto_append H hR hR').symm.trans grown)
  rw [← same] at way
  refine way.of_subset fun e member => ?_
  obtain ⟨event, inside, inEvent⟩ := List.mem_flatMap.mp member
  obtain ⟨tag, rfl, _, _⟩ := H.quiet _ inside
  have own : tag.ev ∈ (subLog (slotRecordId at_ row) (toHostLog evs)).map Tagged.ev :=
    List.mem_map_of_mem (TcpLayerTopRecoverable.subLog_of_mem inside)
  obtain ⟨before, after, split⟩ := List.append_of_mem own
  rw [split, show before ++ tag.ev :: after = before ++ ([tag.ev] ++ after) from rfl,
    Uniq.entries_append, Uniq.entries_append, Uniq.proj_append, Uniq.proj_append]
  exact List.mem_append_right _ (List.mem_append_left _ inEvent)

end TcpLayerTopFrameHost
