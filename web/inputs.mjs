// Each example starts with a separate, editable in-memory world.
const shards = Object.fromEntries(
  ['api', 'billing', 'search', 'web'].flatMap((service, i) =>
    [0, 1, 2].map((j) => [service + '.' + j + '.log', 'INFO\n' + 'ERROR\n'.repeat((i + j) % 3)]),
  ),
);
const samples = {
  AsyncStreams: ['a b', { a: '3\n5', b: '-2\n7' }],
  CheckedCopies: ['a b c', { './input.txt': 'hello' }],
  ConcurrentCounter: ['counter 0', { counter: '1' }],
  LogPeaks: [
    '',
    {
      'api.log': 'INFO',
      'api.log.1': 'ERROR 500\nERROR timeout',
      'billing.log': 'INFO',
      'billing.log.1': 'ok',
    },
  ],
  NestedWorkers: ['', { a: 'a', b: 'b' }],
  ParallelCommit: ['dest', { dest: 'open' }],
  ParallelRead: ['x y', { x: 'A', y: 'B' }],
  ShardAudit: ['', shards],
  StreamSum: ['data', { data: '10\r\n-3\n2' }],
  VerifiedBookingApp: ['snapshot', {}],
  VerifiedCheckpoint: ['progress', { progress: '5' }],
  VerifiedQuota: ['quota.txt', {}, '42'],
};
export function inputs(file) {
  const key = file.match(/^examples\/(\w+)\.taut$/)?.[1];
  const [args, files, stdin = 'Tautic'] = samples[key] ?? ['Alice', { './input.txt': 'hi' }];
  return { args, files: JSON.stringify(files), stdin };
}
