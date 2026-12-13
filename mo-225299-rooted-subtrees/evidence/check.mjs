import {readFileSync as read} from 'node:fs'
import {verify,createPublicKey,createHash} from 'node:crypto'
import assert from 'node:assert/strict'
const get = name => JSON.parse(read(new URL(name,import.meta.url)))
const {certificate:c,signature:s,id,publicKey:k}=get('certificate.json')
const canonical=o=>Array.isArray(o)?'['+o.map(canonical).join(',')+']':o&&typeof o==='object'?'{'+Object.keys(o).sort().map(i=>JSON.stringify(i)+':'+canonical(o[i])).join(',')+'}':JSON.stringify(o)
const info=get('key.json')
assert.equal(info.publicKey,k)
const msg=Buffer.from(canonical(c))
assert(verify(null,msg,createPublicKey({key:{kty:'OKP',crv:'Ed25519',x:k},format:'jwk'}),Buffer.from(s,'base64url')))
assert.equal(createHash('sha256').update(msg).digest('hex').slice(0,16).toUpperCase(),id.replaceAll('-',''))
console.log(id, 'Ed25519 verified',c.holder.handle,c.holder.sharePercent,c.holder.roles.map(x=>x.item))
