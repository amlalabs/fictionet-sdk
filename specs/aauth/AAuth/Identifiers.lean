module

@[expose] public section

/-! The identifier and URL grammars of draft-hardt-oauth-aauth-protocol-11
§5.2 (agent identifiers), §11.1.1 (server identifiers) and §11.1.2 (endpoint
and other URLs), over the exact characters of the value. -/

namespace AAuth.Identifiers

/-- The characters of an identifier as written. §§5.2 and 11.1.1 require
    exact string comparison, which is equality of these lists. -/
abbrev Text := List Char

def lowerLetter (c : Char) : Bool := 97 ≤ c.toNat && c.toNat ≤ 122
def upperLetter (c : Char) : Bool := 65 ≤ c.toNat && c.toNat ≤ 90
def digit (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

/-- The remainder of `text` after `expected`, when `text` starts with it. -/
def stripPrefix : Text → Text → Option Text
  | [], text => some text
  | _ :: _, [] => none
  | a :: expected, b :: text => if a == b then stripPrefix expected text else none

/-- The pieces of `text` between occurrences of `separator`. -/
def splitAt (separator : Char) : Text → List Text
  | [] => [[]]
  | c :: rest =>
    if c == separator then [] :: splitAt separator rest
    else match splitAt separator rest with
      | [] => [[c]]
      | first :: more => (c :: first) :: more

/-- The text before and after the first `separator`. -/
def splitFirst (separator : Char) : Text → Option (Text × Text)
  | [] => none
  | c :: rest =>
    if c == separator then some ([], rest)
    else (splitFirst separator rest).map fun (before, after) => (c :: before, after)

/-- One label of a host name: letters, digits and hyphens, 1 to 63 of them,
    with no hyphen at either end (RFC 1123 §2.1, RFC 5890 §2.3.1). §11.1.1:
    "MUST be lowercase", and "Internationalized domain names MUST use the
    ASCII-Compatible Encoding (ACE) form (A-labels)", so every character is
    a lowercase ASCII letter, a digit or a hyphen. -/
def label (text : Text) : Bool :=
  !text.isEmpty && text.length ≤ 63 &&
    text.all (fun c => lowerLetter c || digit c || c == '-') &&
    text.head? != some '-' && text.getLast? != some '-'

/-- A lowercase domain name in A-label form: labels joined by periods, at
    most 253 characters (RFC 1035 §2.3.4). -/
def domain (host : Text) : Bool :=
  host.length ≤ 253 && (splitAt '.' host).all label

def httpsScheme : Text := ['h', 't', 't', 'p', 's', ':', '/', '/']
def httpScheme : Text := ['h', 't', 't', 'p', ':', '/', '/']
def aauthScheme : Text := ['a', 'a', 'u', 't', 'h', ':']

/-- The host of a server identifier (§11.1.1): the identifier "MUST use the
    https scheme", "MUST contain only scheme and host (no port, path, query,
    or fragment)", "MUST NOT include a trailing slash" and "MUST be
    lowercase". `none` when the value is not a server identifier. -/
def serverHost (identifier : Text) : Option Text :=
  (stripPrefix httpsScheme identifier).filter domain

/-- §11.1.1 server identifiers. -/
def serverIdentifier (identifier : Text) : Bool := (serverHost identifier).isSome

/-- §5.2: the local part "MUST consist of ASCII letters (A-Za-z), digits
    (0-9), hyphen (-), underscore (_), plus (+), and period (.)". -/
def localCharacter (c : Char) : Bool :=
  lowerLetter c || upperLetter c || digit c || c == '-' || c == '_' || c == '+' || c == '.'

/-- The local part and domain of an agent identifier `aauth:local@domain`
    (§5.2). "The local part MUST NOT be empty and MUST NOT exceed 255
    characters. The domain part MUST be a valid domain name conforming to the
    server identifier requirements Section 11.1.1 (without scheme)." -/
def agentParts (identifier : Text) : Option (Text × Text) :=
  ((stripPrefix aauthScheme identifier).bind (splitFirst '@')).filter fun (name, host) =>
    !name.isEmpty && name.length ≤ 255 && name.all localCharacter && domain host

/-- §5.2 agent identifiers. -/
def agentIdentifier (identifier : Text) : Bool := (agentParts identifier).isSome

/-- §5.2: "A top-level agent's local part MUST NOT contain +." -/
def topLevelAgent (identifier : Text) : Bool :=
  match agentParts identifier with
  | some (name, _) => !name.contains '+'
  | none => false

/-- §5.2: "A sub-agent's local part MUST be its parent's local part,
    followed by +, followed by a non-empty discriminator". The identifiers
    share the agent provider's domain. This is how a sub-agent is named; the
    draft forbids deciding parentage from it ("Parties MUST NOT parse the
    local part for protocol decisions"). -/
def namedUnder (parent child : Text) : Bool :=
  match agentParts parent, agentParts child with
  | some (parentName, parentHost), some (childName, childHost) =>
    parentHost == childHost &&
      match stripPrefix (parentName ++ ['+']) childName with
      | some discriminator => !discriminator.isEmpty
      | none => false
  | _, _ => false

/-- §5.2: an agent identifier has the form `aauth:local@domain`, "where
    domain is the AP's domain". `provider` is the agent provider's server
    identifier. -/
def agentOfProvider (provider identifier : Text) : Bool :=
  match serverHost provider, agentParts identifier with
  | some host, some (_, agentHost) => host == agentHost
  | _, _ => false

/-- §11.1.2: the `auth_token_endpoint`, `person_token_endpoint`,
    `authorization_endpoint`, `mission_endpoint` and `callback_endpoint`
    values "MUST use the https scheme and MUST NOT contain a query string or
    a fragment". -/
def endpointUrl (url : Text) : Bool :=
  match stripPrefix httpsScheme url with
  | some rest => !(rest.takeWhile (· != '/')).isEmpty && !rest.contains '?' && !rest.contains '#'
  | none => false

/-- §11.1.2: "The jwks_uri, tos_uri, policy_uri, logo_uri, and logo_dark_uri
    values MUST use the https scheme." -/
def httpsUrl (url : Text) : Bool :=
  match stripPrefix httpsScheme url with
  | some rest => !rest.isEmpty
  | none => false

/-- §11.1.2: with `localhost_callback_allowed`, "the agent MAY use a
    loopback callback URL with the http scheme (http://localhost or
    http://127.0.0.1, any port)" in place of its `callback_endpoint`. The
    exception changes the scheme and host only. -/
def loopbackCallback (url : Text) : Bool :=
  match stripPrefix httpScheme url with
  | some rest =>
    let authority := rest.takeWhile (· != '/')
    let host := authority.takeWhile (· != ':')
    let port := (authority.dropWhile (· != ':')).drop 1
    (host == ['l', 'o', 'c', 'a', 'l', 'h', 'o', 's', 't'] ||
        host == ['1', '2', '7', '.', '0', '.', '0', '.', '1']) &&
      port.all digit && !rest.contains '?' && !rest.contains '#'
  | none => false

/-- The callback an agent may give the interaction endpoint (§11.1.2). -/
def callbackUrl (localhostCallbackAllowed : Bool) (url : Text) : Bool :=
  endpointUrl url || (localhostCallbackAllowed && loopbackCallback url)

theorem agentOfProvider_identifier {provider identifier : Text}
    (owned : agentOfProvider provider identifier = true) :
    serverIdentifier provider = true ∧ agentIdentifier identifier = true := by
  unfold agentOfProvider at owned
  unfold serverIdentifier agentIdentifier
  cases host : serverHost provider <;> cases parts : agentParts identifier <;>
    simp_all

theorem topLevelAgent_identifier {identifier : Text} (top : topLevelAgent identifier = true) :
    agentIdentifier identifier = true := by
  unfold topLevelAgent at top
  unfold agentIdentifier
  cases parts : agentParts identifier <;> simp_all

/-! The draft's own examples (§§5.2 and 11.1.1). -/

example : serverIdentifier "https://agent.example".toList = true := by decide
example : serverIdentifier "https://xn--nxasmq6b.example".toList = true := by decide
example : serverIdentifier "http://agent.example".toList = false := by decide
example : serverIdentifier "https://Agent.Example".toList = false := by decide
example : serverIdentifier "https://agent.example:8443".toList = false := by decide
example : serverIdentifier "https://agent.example/v1".toList = false := by decide
example : serverIdentifier "https://agent.example/".toList = false := by decide

example : agentIdentifier "aauth:assistant-v2@agent.example".toList = true := by decide
example : topLevelAgent "aauth:planner.7f3c@vendor.example".toList = true := by decide
example : topLevelAgent "aauth:planner.7f3c+search1@vendor.example".toList = false := by decide
example : namedUnder "aauth:planner.7f3c@vendor.example".toList
    "aauth:planner.7f3c+search1@vendor.example".toList = true := by decide
example : agentIdentifier "aauth:My Agent@agent.example".toList = false := by decide
example : agentIdentifier "aauth:@agent.example".toList = false := by decide
example : agentIdentifier "aauth:agent@http://agent.example".toList = false := by decide
example : "aauth:Agent@agent.example".toList ≠ "aauth:agent@agent.example".toList := by decide
example : agentOfProvider "https://agent.example".toList
    "aauth:assistant-v2@agent.example".toList = true := by decide
example : agentOfProvider "https://agent.example".toList
    "aauth:assistant-v2@vendor.example".toList = false := by decide

example : endpointUrl "https://ps.example/token".toList = true := by decide
example : endpointUrl "https://ps.example/token?x=1".toList = false := by decide
example : endpointUrl "http://ps.example/token".toList = false := by decide
example : callbackUrl true "http://localhost:8123/callback".toList = true := by decide
example : callbackUrl true "http://127.0.0.1/callback".toList = true := by decide
example : callbackUrl false "http://localhost:8123/callback".toList = false := by decide
example : callbackUrl true "http://example.com/callback".toList = false := by decide

end AAuth.Identifiers
