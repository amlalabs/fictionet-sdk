import Ipv4SendWalk
import IpLayer.Lemmas.Options4.Originated
import IpLayer.Lemmas.SpecFields.HostPaths

/-! # Options that some datagram carries are fit to be sent

`OptionsSendable` says that IP may build some datagram for a request with these options. They then frame and keep every
rule of a sender (`AreaOk`), and a Timestamp option among them in which nothing is recorded yet has room for the step
of the originating host. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole Ipv4Options

set_option autoImplicit false

namespace IpLayerOptions

/-- What two options have in common when one is sent for the other. -/
private structure Alike (op op' : Ipv4Option) : Prop where
  once : op.onceKind = op'.onceKind
  route : op.isSourceRoute = op'.isSourceRoute
  security : ∀ s c h t, op = .security s c h t → op' = op
  other : ∀ t data, op = .other t data → op' = op

private theorem alike {me : BitVec 32} {clockMs : Nat} {time : Option Nat} {supplied sent : List Ipv4Option}
    (originated : Ipv4OriginatedOptions me clockMs time supplied sent) {i : Nat} {op : Ipv4Option}
    (at_ : supplied[i]? = some op) : ∃ op', sent[i]? = some op' ∧ Alike op op' := by
  obtain ⟨-, long, each⟩ := originated
  have lt : i < supplied.length := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨sent[i]'(long ▸ lt), List.getElem?_eq_getElem _, ?_⟩
  have step := each i op _ at_ (List.getElem?_eq_getElem (long ▸ lt))
  split at step
  · obtain ⟨_, _, _, _, is, -, -⟩ := step
    rw [is]
    exact ⟨rfl, rfl, by simp, by simp⟩
  · rw [step]
    exact ⟨rfl, rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- What `requestOptions4` reads. -/
private theorem of_request {area : Bytes} {supplied : List Ipv4Option} (is : requestOptions4 area = some supplied) :
    (frameIpv4Options 20 area).error = none ∧ (∀ o ∈ (frameIpv4Options 20 area).padding, o = 0) ∧
      ∃ opts, interpretAll (frameIpv4Options 20 area).items true = .ok opts ∧ supplied = opts.map Prod.snd := by
  unfold requestOptions4 at is
  dsimp only at is
  split at is
  · rename_i clean read
    split_ifs at is with zero
    exact ⟨clean, zero, _, read, (Option.some.inj is).symm⟩
  · cases is

/-- The options of an encoded datagram stand in its header, and break no rule there. -/
private theorem carried {d : Ipv4Datagram} {b : Bytes} (encodes : Ipv4Encodes d b) : ∃ area : Bytes,
    d.header.options = (frameIpv4Options 20 area).items.map (decodeIpv4Option ·.2) ∧
      ∀ e, ¬ Ipv4OptionsError area e true := by
  obtain ⟨-, -, -, -, -, opts, read, is⟩ := Witness.meaning_parts encodes.2.2.2.2
  refine ⟨_, ?_, Ipv4SendWalk.no_options_error encodes⟩
  rw [is, Witness.interpretAll_value read]
  simp [Function.comp_def]

theorem of_sendable {options : Bytes} (sendable : OptionsSendable options) :
    (options.length ≤ 40 ∧ options.length % 4 = 0) ∧ AreaOk options ∧ ¬ NoRoom options := by
  obtain ⟨cfg, clockMs, req, d, rfl, built⟩ := sendable
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, payload, ⟨supplied, time, request, originated⟩, total, ⟨b, encodes⟩, -⟩ := built
  obtain ⟨clean, zero, opts, read, rfl⟩ := of_request request
  obtain ⟨area, holds, fine⟩ := carried encodes
  have security := encodes.2.2.2.1
  obtain ⟨whole, words, few, size⟩ := Witness.size_of_encodes encodes
  rw [payload] at size
  rw [Witness.interpretAll_value read, List.map_map] at originated
  -- The option at place `i` of the request, and the one that the datagram carries there.
  have place {i p : Nat} {r : RawOption} (at_ : (frameIpv4Options 20 req.options).items[i]? = some (p, r)) :
      ∃ p' r', (frameIpv4Options 20 area).items[i]? = some (p', r') ∧
        Alike (decodeIpv4Option r) (decodeIpv4Option r') := by
    obtain ⟨op', at', like⟩ := alike originated (i := i) (op := decodeIpv4Option r) (by simp [at_])
    rw [holds, List.getElem?_map, Option.map_eq_some_iff] at at'
    obtain ⟨⟨p', r'⟩, at', rfl⟩ := at'
    exact ⟨p', r', at', like⟩
  refine ⟨by omega, ⟨clean, zero, Ipv4SendWalk.walk_of_valid _ ?_ ?_⟩, ?_⟩
  · rintro e (bad | ⟨p, r, mem, bad⟩ | ⟨i, j, pi, pj, ri, rj, k, lt, ati, atj, ki, kj, strict, -⟩ |
      ⟨i, j, pi, pj, ri, rj, lt, ati, atj, ki, kj, ne, -⟩ | ⟨k, lt, bad, -⟩)
    · rw [clean] at bad; cases bad
    · rw [Witness.interpretAll_ok read p r mem] at bad; cases bad
    · obtain ⟨_, _, ati, likei⟩ := place ati
      obtain ⟨_, _, atj, likej⟩ := place atj
      exact fine _ (.inr (.inr (.inl ⟨i, j, _, _, _, _, k, lt, ati, atj, likei.once ▸ ki, likej.once ▸ kj, strict, rfl⟩)))
    · obtain ⟨_, _, ati, likei⟩ := place ati
      obtain ⟨_, _, atj, likej⟩ := place atj
      exact fine _ (.inr (.inr (.inr (.inl ⟨i, j, _, _, _, _, lt, ati, atj, likei.route ▸ ki, likej.route ▸ kj,
        likei.once ▸ likej.once ▸ ne, rfl⟩))))
    · exact bad (by simp [byteAt, List.getElem?_eq_getElem lt, zero _ (List.getElem_mem lt)])
  · intro p r mem bad
    obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨p', r', at', like⟩ := place at_
    have allowed := security (decodeIpv4Option r') (by
      rw [holds]; exact List.mem_map.mpr ⟨(p', r'), List.mem_of_getElem? at', rfl⟩)
    match r, bad with
    | .tlv t len data, ⟨is, bad⟩ =>
      subst is
      by_cases eleven : len = 11
      · subst eleven
        rw [like.security _ _ _ _ rfl] at allowed
        exact bad.elim (· rfl) (· allowed)
      · have is : decodeIpv4Option (.tlv 130 len data) = .other 130 data := by simp [decodeIpv4Option, eleven]
        rw [like.other 130 data is, is] at allowed
        exact allowed
  · rintro ⟨p, len, data, mem, first, none⟩
    obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
    obtain ⟨op', at', -⟩ := alike originated (i := i) (op := decodeIpv4Option (.tlv 68 len data)) (by simp [at_])
    have step := originated.2.2 i _ _ (by simp [at_]; rfl) at'
    simp only [decode68, first] at step
    obtain ⟨_, _, _, ts, -, -, step⟩ := step
    exact none _ _ _ _ _ step

/-- The options of a datagram that IP builds are fit to be sent. The DF bit makes no difference. -/
theorem sendable_of_built {cfg : HostConfig} {clockMs : Nat} {req : Send} {d : Ipv4Datagram} {floorHeld : Bool}
    (built : Ipv4Built cfg clockMs req d floorHeld) : OptionsSendable req.options :=
  ⟨cfg, clockMs, { req with dfMode := if req.df4 floorHeld then .Do else .Dont }, d, rfl,
    Ipv4BuiltFields.spec { built.fields with
      ttl_eq := built.fields.ttl_eq, may_send := built.fields.may_send
      df_honored := by rw [built.fields.df_honored]; cases req.df4 floorHeld <;> rfl }⟩

end IpLayerOptions
